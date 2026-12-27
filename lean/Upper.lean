import Bridge
import Compiler
import Witness

/-!
The coupled witness runs inside the three-tag fiber equations of Compiler.
The only hypothesis for the upper bound says that squaring the source seed
L times produces an accepted support. There are no rigidity or timing
assumptions, and no hypothesis about target supports or target costs.
-/
namespace Synchronization.Upper
open SyncCompiler SyncCompiler.Source
open Witness (iter)

def convert : Witness.Term → Term
  | .x => .x
  | .w t => .w (convert t)
  | .f s t => .f (convert s) (convert t)

theorem size (s : Witness.Term) : (convert s).h = s.ht ∧ (convert s).k = s.lf := by
  induction s with
  | x => exact ⟨rfl, rfl⟩
  | w u ih => simp [convert, Term.h, Term.k, Witness.Term.ht, Witness.Term.lf, ih]
  | f u v hu hv => simp [convert, Term.h, Term.k, Witness.Term.ht, Witness.Term.lf, hu, hv]

def witness (L : Nat) := convert (Witness.Term.finalTree L)
variable (a : Source)
def ev (s : Witness.Term) := a.support (convert s)
def lrep (X Y : SyncCompiler.Sub a.B) := a.rep X Y a.zero
def rrep (X Y : SyncCompiler.Sub a.B) := a.rep X a.zero Y
def next (Y : SyncCompiler.Sub a.B) := a.image Y Y

theorem ordinary {s D L} (h : ev a s = lrep a D L) :
    ev a (Witness.Term.sq s) = lrep a (a.reset L L) D ∧
    ev a (Witness.Term.sq (.w s)) = rrep a (a.reset L L) D := by
  change a.mul (ev a s) (ev a s) = _ ∧
    a.mul (a.flip (ev a s)) (a.flip (ev a s)) = _
  simp only [h,lrep,rrep,mul,rep,Source.flip,noImageRight,noRRLeft]
  simp [zero]
  rfl

theorem mixed (s t X Y) (hs : ev a s = lrep a X Y) (ht : ev a t = rrep a X Y) :
    ev a (.f s t) = lrep a (next a Y) X ∧
    ev a (.f (.w s) (.w t)) = rrep a (next a Y) X := by
  change a.mul (ev a s) (ev a t) = _ ∧
    a.mul (a.flip (ev a s)) (a.flip (ev a t)) = _
  simp only [hs,ht,lrep,rrep,mul,rep,Source.flip,noImageLeft,noResetRight,noRRLeft]
  simp [zero,next]
  rfl

theorem seeds :
    ev a (Witness.Term.pair 0).1 = lrep a a.C a.C ∧
    ev a (Witness.Term.pair 0).2 = rrep a a.C a.C := by
  have hp : ∀ i, a.U (a.poison i) :=
    fun i => .inr (.inr (.inr ⟨i,rfl,⟨_,trivial,a.sp i⟩,⟨_,trivial,a.sp i⟩⟩))
  have ru : a.reset a.U a.U = a.C :=
    a.resetC (fun i => ⟨_,hp i,a.sp i⟩) (fun inc => a.bad a.first (inc (hp a.first)))
  have first : ev a (Witness.Term.sq .x) = a.rep a.U a.whole a.whole := by
    unfold U whole
    simp [ev, Witness.Term.sq, convert, support, mul, rep]
  have second : ev a (Witness.Term.sq (Witness.Term.sq .x)) = lrep a a.U a.U := by
    change a.mul (ev a (Witness.Term.sq .x)) (ev a (Witness.Term.sq .x)) = _
    rw [first]
    unfold lrep U
    simp [mul,rep]
    rfl
  have third := (ordinary a second).1
  rw [ru] at third
  have fourth := ordinary a third
  rw [ru] at fourth
  exact fourth

theorem attain (L : Nat) (ok : Inc (iter (next a) L a.C) a.good) :
    a.support (witness L) = a.rep a.zero a.zero a.zero ∧
    (witness L).h = 4*L+6 ∧ (witness L).k = 2^(2*L+6) := by
  constructor
  · apply Witness.Term.final_value a.C (iter (next a) L a.C) (next a)
      (ev a) (lrep a) (rrep a) _ (seeds a).1 (seeds a).2 (mixed a) _ L rfl
    intro t h
    have penultimate := (ordinary a h).1
    rw [a.resetZero ok] at penultimate
    have last := (ordinary a penultimate).1
    rw [a.resetZero ok] at last
    exact last
  · unfold witness
    rw [(size _).1, (size _).2]
    exact Witness.Term.final_costs L

theorem attain_path (path : Nat → SyncCompiler.Sub a.B) (start : path 0 = a.C)
    (step : ∀ j, a.image (path j) (path j) = path (j+1))
    (L : Nat) (ok : Inc (path L) a.good) :
    ¬a.Data (a.support (witness L)) ∧
    (witness L).h = 4*L+6 ∧ (witness L).k = 2^(2*L+6) := by
  have eq (j : Nat) : iter (next a) j a.C = path j := by
    induction j with
    | zero => exact start.symm
    | succ j ih => rw [iter, ih]; exact step j
  obtain ⟨h,hc⟩ := attain a L (by rw [eq]; exact ok)
  exact ⟨by simp [h, Data, rep, zero, Has],hc⟩


theorem joint {L : Nat} (o : Synchronization.Bridge.Orbit a L)
    (arrive : Inc (o.path L) a.good) :
    (¬a.Data (a.support (witness L)) ∧
      (witness L).h = 4*L+6 ∧ (witness L).k = 2^(2*L+6)) ∧
    (∀ t, ¬a.Data (a.support t) → 4*L+6 ≤ t.h ∧ 2^(2*L+6) ≤ t.k) :=
  ⟨attain_path a o.path o.start o.next L arrive, o.lower⟩

variable {L : Nat}

/-- an exact-depth full binary source tree -/
def perfect : Nat → Tree
  | 0 => .e
  | k+1 => .g (perfect k) (perfect k)

theorem fullTree (o : Synchronization.Bridge.Orbit a L) (j : Nat) :
    a.value (perfect j) = o.path j ∧ (perfect j).h = j ∧ (perfect j).k = 2^j := by
  induction j with
  | zero => exact ⟨o.start.symm,rfl,rfl⟩
  | succ j ih =>
    simp only [perfect, value, Tree.h, Tree.k, ih.1, ih.2.1, ih.2.2, Nat.pow_succ]
    exact ⟨o.next j, by omega⟩

theorem sourceCover (laws : a.Laws) (t : Tree) : a.Cover (a.value t) ∧ 1 ≤ t.k := by
  induction t with
  | e => exact ⟨fun i => ⟨_, ⟨i, rfl⟩, a.sc i⟩, Nat.le_refl 1⟩
  | g s t ih jh =>
    exact ⟨laws.cover ih.1 jh.1, Nat.le_trans ih.2 (Nat.le_add_right _ _)⟩

theorem sourceCost (o : Synchronization.Bridge.Orbit a L)
    (t : Tree) (ok : Inc (a.value t) a.good) : L ≤ t.h ∧ 2^L ≤ t.k := by
  have path (r : Nat) : iter (next a) r a.C = o.path r := by
    induction r with
    | zero => exact o.start.symm
    | succ r ih => rw [Witness.iter, ih]; exact o.next r
  have strengthen (s : Tree) (k d : Nat) (budget : d+k ≤ L) (cl : a.Clean (a.value s))
      (arr : Inc (iter (next a) k (a.value s)) a.good) : d ≤ s.h ∧ 2^d ≤ s.k := by
    induction s generalizing k d with
    | e =>
      rw [value, path] at arr
      have := o.first k arr
      have hd : d = 0 := by omega
      simp [hd,Tree.h,Tree.k]
    | g s u is' iu =>
      obtain ⟨cs,ps⟩ := sourceCover a o.laws s
      obtain ⟨cu,pu⟩ := sourceCover a o.laws u
      have eq := o.rigid cs cu cl
      have cleanS : a.Clean (a.value s) :=
        fun i hi => cl i (o.laws.persist cs cu i (.inl hi))
      rw [value, ← eq] at arr
      change Inc (iter (next a) k (next a (a.value s))) a.good at arr
      rw [Witness.iter_right] at arr
      cases d with
      | zero => exact ⟨Nat.zero_le _, Nat.le_trans ps (Nat.le_add_right _ _)⟩
      | succ d =>
        obtain ⟨hs,ks⟩ := is' (k+1) d (by omega) cleanS arr
        rw [eq] at cleanS arr
        obtain ⟨hu,ku⟩ := iu (k+1) d (by omega) cleanS arr
        simp only [Tree.h, Tree.k, Nat.pow_succ]
        omega
  exact strengthen t 0 L (by omega) (fun i hi => a.bad i (ok hi)) ok

theorem exactCosts (o : Synchronization.Bridge.Orbit a L)
    (arrive : Inc (o.path L) a.good) :
    (a.Singleton (witness L) ∧
      (witness L).h = 4*L+6 ∧ (witness L).k = 2^(2*L+6)) ∧
    (∀ t, a.Singleton t → 4*L+6 ≤ t.h ∧ 2^(2*L+6) ≤ t.k) := by
  obtain ⟨⟨sync, cost⟩, lo⟩ := joint a o arrive
  exact ⟨⟨(a.singletonIff o.laws _).mpr sync, cost⟩,
    fun t h => lo t ((a.singletonIff o.laws t).mp h)⟩

#print axioms fullTree
#print axioms sourceCost
#print axioms exactCosts
end Synchronization.Upper
