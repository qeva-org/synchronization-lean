import Count
import ClockLink

/-!
Theorem 1.1 at arbitrary sizes. The extra inputs are clones of the
D-tagged neutral state. Every leaf receives an independent input from
the entire padded carrier.
-/
namespace Synchronization.Padded
open Witness Witness.Padding Rigidity
open SyncCompiler.Source (Atom)

abbrev Carrier (n r : Nat) := Atom (State n) ⊕ Fin r
def fixed (n : Nat) : Atom (State n) := .D (.neutral false)
noncomputable def binary (n r : Nat) : Carrier n r → Carrier n r → Carrier n r :=
  bin (source n).table (fixed n)
def unary (n r : Nat) : Carrier n r → Carrier n r := un (source n).swap

theorem comm (n r : Nat) (x y : Carrier n r) :
    binary n r x y = binary n r y x :=
  congrArg Sum.inl ((source n).table_comm meet_symm _ _)

theorem oneSwap (n r : Nat) :
    ∃ p q : Carrier n r, p ≠ q ∧ unary n r p = q ∧ unary n r q = p ∧
      ∀ x, x ≠ p → x ≠ q → unary n r x = x := by
  refine ⟨.inl .p,.inl .q, (by intro h; cases h), rfl, rfl, ?_⟩
  intro x hp hq
  cases x with
  | inl z => cases z <;> first | contradiction | rfl
  | inr => rfl

def Input (A : Type) : Term → Type
  | .x => A
  | .w s => Input A s
  | .f s t => Input A s × Input A t

noncomputable def val (n r : Nat) : (t : Term) → Input (Carrier n r) t → Carrier n r
  | .x, i => i
  | .w s, i => unary n r (val n r s i)
  | .f s t, i => binary n r (val n r s i.1) (val n r t i.2)

def Sync (n r : Nat) (t : Term) := ∃ z, ∀ i, val n r t i = z

theorem image (n r : Nat) (t : Term) (z : Carrier n r) :
    (∃ i, val n r t i = z) ↔ supp (binary n r) (unary n r) t z := by
  induction t generalizing z with
  | x => exact ⟨fun _ => trivial, fun _ => ⟨z,rfl⟩⟩
  | w t ih =>
    constructor
    · rintro ⟨i,rfl⟩
      exact ⟨_, (ih _).mp ⟨i,rfl⟩, rfl⟩
    · rintro ⟨x,hx,rfl⟩
      obtain ⟨i,rfl⟩ := (ih x).mpr hx
      exact ⟨i,rfl⟩
  | f s t il ir =>
    constructor
    · rintro ⟨i,rfl⟩
      exact ⟨_, _, (il _).mp ⟨i.1,rfl⟩, (ir _).mp ⟨i.2,rfl⟩, rfl⟩
    · rintro ⟨x,y,hx,hy,rfl⟩
      obtain ⟨i,rfl⟩ := (il x).mpr hx
      obtain ⟨j,rfl⟩ := (ir y).mpr hy
      exact ⟨(i,j),rfl⟩

def anyInput (n r : Nat) : (t : Term) → Input (Carrier n r) t
  | .x => Sum.inl Atom.p
  | .w t => anyInput n r t
  | .f s t => (anyInput n r s,anyInput n r t)

theorem equiv (n r : Nat) (t : Term) :
    Sync n r t ↔ (source n).Singleton (Upper.convert t) := by
  have hs : Sync n r t ↔ single (supp (binary n r) (unary n r) t) := by
    constructor
    · rintro ⟨z, h⟩
      refine ⟨z,(image n r t z).mp ⟨_, h (anyInput n r t)⟩,?_⟩
      intro y hy
      obtain ⟨i,rfl⟩ := (image n r t y).mpr hy
      exact h i
    · rintro ⟨z,_,h⟩
      exact ⟨z, fun i => h _ ((image n r t _).mp ⟨i,rfl⟩)⟩
  have old : supp (source n).table (source n).swap t =
      (source n).Run (Upper.convert t) := by
    clear hs
    induction t with
    | x => rfl
    | w s ih =>
      funext z
      simp only [supp, Upper.convert, SyncCompiler.Source.Run, ih]
    | f s t il ir =>
      funext z
      simp only [supp, Upper.convert, SyncCompiler.Source.Run, il, ir]
  have onto : ∀ x, ∃ y, (source n).swap y = x := by
    intro x
    exact ⟨(source n).swap x, by cases x <;> rfl⟩
  rw [hs]
  refine Iff.trans (sameShapes (B := Fin r) (source n).table (source n).swap
    (fixed n) rfl onto ⟨.p,.q,by intro h; cases h⟩ t) ?_
  rw [old]
  rfl

theorem exactPadding (n r : Nat) (hn : 3 ≤ n) :
    let L := n*(2^n-1)
    (Sync n r (Term.finalTree L) ∧
      (Term.finalTree L).ht = 4*L+6 ∧ (Term.finalTree L).lf = 2^(2*L+6)) ∧
    (∀ t, Sync n r t → 4*L+6 ≤ t.ht ∧ 2^(2*L+6) ≤ t.lf) := by
  obtain ⟨⟨hw,_⟩,lower⟩ := Upper.exactCosts _ (ClockLink.counterOrbit n hn)
    (ClockLink.counterAccepted n hn)
  refine ⟨⟨(equiv n r _).mpr hw,Term.final_costs _⟩,?_⟩
  intro t h
  have lo := lower _ ((equiv n r t).mp h)
  rw [(Upper.size t).1,(Upper.size t).2] at lo
  exact lo

theorem allSizes (N : Nat) (hN : 62 ≤ N) :
    let n := (N-8)/18
    let r := N-(18*n+8)
    let L := n*(2^n-1)
    Nonempty (Count.Numbering (Carrier n r) N) ∧
    (∀ x y, binary n r x y = binary n r y x) ∧
    (∃ p q : Carrier n r, p ≠ q ∧ unary n r p = q ∧ unary n r q = p ∧
      ∀ x, x ≠ p → x ≠ q → unary n r x = x) ∧
    (Sync n r (Term.finalTree L) ∧
      (Term.finalTree L).ht = 4*L+6 ∧ (Term.finalTree L).lf = 2^(2*L+6)) ∧
    (∀ t, Sync n r t → 4*L+6 ≤ t.ht ∧ 2^(2*L+6) ≤ t.lf) := by
  let n := (N-8)/18
  let r := N-(18*n+8)
  have vals := count N hN
  have hn : 3 ≤ n := vals.1
  have size : 18*n+8+r = N := by dsimp [r,n]; omega
  have num : Count.Numbering (Carrier n r) N :=
    size ▸ Count.padded n r
  exact ⟨⟨num⟩, comm n r, oneSwap n r, exactPadding n r hn⟩

#print axioms exactPadding
#print axioms allSizes
end Synchronization.Padded
