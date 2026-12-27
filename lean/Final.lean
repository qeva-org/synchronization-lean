import Count
import ClockLink

/-!
The first family in Theorem 1.1 on its actual table, with both inverse
numberings, its single swap, its diagonal identity, and both exact optima
for independent assignments. No parameters other than n and 3 ≤ n.
-/
namespace Synchronization.Final
open SyncCompiler SyncCompiler.Source Rigidity

def SingleSwap {α : Type} (w : α → α) : Prop :=
  ∃ p q, p ≠ q ∧ w p = q ∧ w q = p ∧ ∀ x, x ≠ p → x ≠ q → w x = x

theorem swap_spec (a : Source) : SingleSwap a.swap := by
  refine ⟨.p,.q,by simp,rfl,rfl,?_⟩
  intro x hp hq
  cases x <;> first | rfl | contradiction

def Costs (a : Source) (H M : Nat) : Prop :=
  (∃ t z, (∀ i, a.evaluate t i = z) ∧ t.h = H ∧ t.k = M) ∧
  (∀ t, (∃ z, ∀ i, a.evaluate t i = z) → H ≤ t.h ∧ M ≤ t.k)

theorem counter (n : Nat) (hn : 3 ≤ n) :
    let L := n*(2^n-1)
    let a := source n
    Nonempty (Count.Numbering (Atom a.B) (18*n+8)) ∧
    (∀ x y, a.table x y = a.table y x) ∧
    SingleSwap a.swap ∧
    (∀ x, a.table (a.table x x) (a.table x x) = .p) ∧
    (∃ x y, a.table x x ≠ a.table y y) ∧
    Costs a (4*L+6) (2^(2*L+6)) := by
  dsimp only
  have e := ClockLink.exactCounter n hn
  dsimp only at e
  obtain ⟨⟨⟨z,hz⟩,hh,hk⟩,lo⟩ := e
  exact ⟨⟨Count.target n⟩,(source n).table_comm Rigidity.meet_symm,
    swap_spec _,(source n).diagonal,(source n).nonconstant,
    ⟨⟨Upper.witness _,z,hz,hh,hk⟩,lo⟩⟩

/-- A closed instance. No enumeration of the expanded tree is required. -/
theorem example62 :
    Nonempty (Count.Numbering (Atom (source 3).B) 62) ∧
    Costs (source 3) 90 281474976710656 := by
  have h := counter 3 (Nat.le_refl _)
  exact ⟨h.1,h.2.2.2.2.2⟩

#print axioms counter
#print axioms example62
end Synchronization.Final
