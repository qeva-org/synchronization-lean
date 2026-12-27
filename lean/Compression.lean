import ClockLink

/-!
Section 7. Each line records the fully expanded syntax of one gate.
New lines are prepended so operands must come from strictly earlier
lines. The one input symbol costs no gates. Repeated references to
a line give fresh inputs when the resulting term is evaluated.
-/
namespace Synchronization.Compression
open SyncCompiler SyncCompiler.Source

/-- A straight-line program using exactly k operations, in reverse order.
    The expanded terms name the available lines and may repeat. -/
inductive Built : Nat → List Term → Prop where
  | input : Built 0 [.x]
  | unary {k l s} : Built k l → s ∈ l → Built (k+1) (.w s :: l)
  | binary {k l s y} : Built k l → s ∈ l → y ∈ l → Built (k+1) (.f s y :: l)

theorem height_bound {k l} (p : Built k l) :
    ∀ t ∈ l, t.h ≤ k := by
  induction p with
  | input =>
    intro t ht
    have e : t = Term.x := List.mem_singleton.mp ht
    simp [e,Term.h]
  | @unary k l s _ hx ih =>
    intro t ht
    rcases List.mem_cons.mp ht with rfl | tail
    · have h := ih _ hx
      rw [Term.h]
      omega
    · exact Nat.le.step (ih t tail)
  | @binary k l s y _ hx hy ih =>
    intro t ht
    rcases List.mem_cons.mp ht with rfl | tail
    · have h := ih _ hx
      have j := ih _ hy
      rw [Term.h]
      omega
    · exact Nat.le.step (ih t tail)

theorem head {s : Term} {l : List Term} : s ∈ s :: l := List.mem_cons_self
theorem keep {s : Term} {l : List Term} (h : s ∈ l) (y : Term) :
    s ∈ y :: l := List.mem_cons.mpr (.inr h)

def left (r : Nat) := Upper.convert (Witness.Term.pair r).1
def right (r : Nat) := Upper.convert (Witness.Term.pair r).2

/-- Share the first three squares. Add a square for the left term
    and a unary gate followed by a square for the right term. -/
theorem initial :
    ∃ l, Built 6 l ∧ left 0 ∈ l ∧ right 0 ∈ l := by
  have a := Built.binary Built.input head head
  have b := Built.binary a head head
  have c := Built.binary b head head
  have d := Built.binary c head head
  have e := Built.unary d (keep head _)
  have f := Built.binary e head head
  exact ⟨_,f,keep (keep head _) _,head⟩

/-- A single coupled update takes four more lines. -/
theorem advance {k l r} (p : Built k l) (u : left r ∈ l) (v : right r ∈ l) :
    ∃ m, Built (k+4) m ∧ left (r+1) ∈ m ∧ right (r+1) ∈ m := by
  have a := Built.binary p u v
  have b := Built.unary a (keep u _)
  have c := Built.unary b (keep (keep v _) _)
  have d := Built.binary c (keep head _) head
  exact ⟨_,d,keep (keep (keep head _) _) _,head⟩

theorem paired (r : Nat) :
    ∃ l, Built (6+4*r) l ∧ left r ∈ l ∧ right r ∈ l := by
  induction r with
  | zero => exact initial
  | succ r ih =>
    obtain ⟨l,p,u,v⟩ := ih
    rw [show 6 + 4*(r+1) = 6 + 4*r + 4 by omega]
    exact advance p u v

def Stores (k : Nat) (t : Term) : Prop := ∃ l, Built k l ∧ t ∈ l

/-- Two final ordinary squares produce exactly the witness of Section 3.4. -/
theorem store_witness (L : Nat) : Stores (8*L+8) (Upper.witness L) := by
  obtain ⟨l,p,u,_⟩ := paired (2*L)
  have a := Built.binary p u u
  have b := Built.binary a head head
  rw [show 8*L+8 = 6+4*(2*L)+1+1 by omega]
  exact ⟨_,b,head⟩

def Feasible (a : Source) (k : Nat) : Prop :=
  ∃ t, Stores k t ∧ ∃ z, ∀ i, a.evaluate t i = z

/-- D is the minimum operation count for a synchronizing unfolding. -/
theorem dag_bounds (n : Nat) (hn : 3 ≤ n) :
    let L := n*(2^n-1)
    let a := Rigidity.source n
    ∃ D, Feasible a D ∧ (∀ k, Feasible a k → D ≤ k) ∧
      4*L+6 ≤ D ∧ D ≤ 8*L+8 := by
  dsimp only
  obtain ⟨⟨sync,_,_⟩,lower⟩ := ClockLink.exactCounter n hn
  let L := n*(2^n-1)
  have feasible : Feasible (Rigidity.source n) (8*L+8) :=
    ⟨Upper.witness L,store_witness L,sync⟩
  obtain ⟨D,hd,least⟩ := Bridge.least _ _ feasible
  refine ⟨D,hd,least,?_,least _ feasible⟩
  obtain ⟨t,⟨l,p,ht⟩,hs⟩ := hd
  exact Nat.le_trans (lower t hs).1 (height_bound p t ht)

#print axioms height_bound
#print axioms store_witness
#print axioms dag_bounds
end Synchronization.Compression
