import Upper
import Rigidity
import Witness

/-!
Identify a split list and a legal configuration at every tick.
Testing the token at the predecessor of i singles out the next receiver.
-/
namespace Synchronization.ClockLink
open Rigidity Witness Witness.Clock
variable {n : Nat}

def token : Digit → Option Bool
  | .plain _ => none
  | .idle _ => some false
  | .carry => some true

structure Rep (t : Tape) (q : Config n) : Prop where
  len : t.done.length + t.todo.length = n
  todo : t.todo ≠ []
  bits : ∀ i : Fin n, (t.done ++ t.todo)[i.val]? = some (q i).bit
  mark : ∀ i : Fin n,
    token (q (prev i)) = if i.val = t.done.length then some t.carry else none

theorem initRep (n : Nat) (hn : 0 < n) (b : Bool) :
    Rep ⟨[],List.replicate n b,false⟩ (initial n b) := by
  constructor
  · simp
  · simp; omega
  · intro i
    simp [i.isLt, initial]
    split <;> rfl
  · intro i
    simp only [initial, prev, List.length_nil]
    split <;> split <;> first | rfl | omega

theorem prevOnto (i : Fin n) : ∃ j, prev j = i := by
  refine ⟨⟨if i.val = n-1 then 0 else i.val+1, by split <;> omega⟩, ?_⟩
  apply Fin.ext
  simp only [prev]
  split <;> split <;> omega

theorem eqConfig {t : Tape} {q p : Config n} (h : Rep t q) (g : Rep t p) : q = p := by
  funext i
  have eq := Option.some.inj ((h.bits i).symm.trans (g.bits i))
  obtain ⟨j,rfl⟩ := prevOnto i
  have mk := (h.mark j).trans (g.mark j).symm
  cases eq1 : q (prev j) <;> cases eq2 : p (prev j) <;>
    simp_all [token, Digit.bit]

theorem eqGoal {t : Tape} (hn : 0 < n) (h : Rep t (initial n true)) : t = goal n := by
  have m := (h.mark ⟨0,hn⟩).symm.trans ((initRep n hn true).mark ⟨0,hn⟩)
  obtain ⟨d,xs,c⟩ := t
  simp only [List.length_nil, if_true] at m
  split at m
  · have hnil : d = [] := List.length_eq_zero_iff.mp (by omega)
    have hc : c = false := Option.some.inj m
    subst c d
    have he : xs = List.replicate n true := by
      have len := h.len
      simp at len
      apply List.ext_getElem?
      intro i
      by_cases hi : i < n
      · have eq := (h.bits ⟨i,hi⟩).trans ((initRep n hn true).bits ⟨i,hi⟩).symm
        simpa using eq
      · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by simp; omega)]
    rw [he]
    rfl
  · contradiction

theorem localUpdate (i : Fin n) (q : Config n) (b c : Bool)
    (hb : (q i).bit = b) (hm : token (q (prev i)) = some c) :
    let k := if i.val = 0 then true else c
    (update q i).bit = (b ^^ k) ∧ token (update q i) = some (b && k) := by
  simp only [update, advance]
  cases h : q (prev i) <;> simp [h,token] at hm
  all_goals subst c; rw [hb]; cases b <;> by_cases e : i.val = 0 <;>
    simp [e, incr, Digit.bit, token]

theorem unchanged (i : Fin n) (q : Config n) (hm : token (q (prev i)) = none) :
    (update q i).bit = (q i).bit ∧ token (update q i) = none := by
  simp only [update, advance]
  cases h : q (prev i) <;> simp [h,token] at hm
  exact ⟨rfl,rfl⟩

theorem updateRep {t : Tape} {q : Config n} (h : Rep t q) : Rep (tick t) (update q) := by
  obtain ⟨d,xs,c⟩ := t
  have len := h.len
  obtain _|⟨b,xs⟩ := xs
  · exact False.elim (h.todo rfl)
  simp only [List.length_cons] at len
  let k := trigger d c
  have active (i : Fin n) (hi : i.val = d.length) :
      (update q i).bit = (b ^^ k) ∧ token (update q i) = some (b && k) := by
    have eq : (q i).bit = b := by
      have e := h.bits i
      change (d ++ (b::xs))[i.val]? = some _ at e
      rw [hi, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self] at e
      exact Option.some.inj e.symm
    have mark := h.mark i
    simp only [hi,if_true] at mark
    have go := localUpdate i q b c eq mark
    simpa [k,trigger,hi] using go
  have other (i : Fin n) (hi : i.val ≠ d.length) :
      (update q i).bit = (q i).bit ∧ token (update q i) = none := by
    apply unchanged
    have e := h.mark i
    simp only [hi,if_false] at e
    exact e
  have word : (tick ⟨d,b::xs,c⟩).done ++ (tick ⟨d,b::xs,c⟩).todo =
      d ++ ((b ^^ k)::xs) := by
    simp only [tick]
    split
    · subst xs; rfl
    · simp [List.append_assoc,k]
  have pos (i : Fin n) :
      (prev i).val = d.length ↔ i.val = (tick ⟨d,b::xs,c⟩).done.length := by
    simp only [prev, tick]
    by_cases hx : xs = []
    · subst xs
      simp only [if_true, List.length_nil] at *
      split <;> omega
    · have hp : 0 < xs.length := List.length_pos_iff.mpr hx
      simp only [hx, if_false, List.length_append, List.length_singleton]
      split <;> omega
  constructor
  · simp only [tick]
    split <;> simp_all only [List.length_append,List.length_singleton,List.length_nil] <;> omega
  · simp only [tick]
    split <;> simp_all
  · intro i
    rw [word]
    by_cases hi : i.val = d.length
    · rw [List.getElem?_append_right (by omega), show i.val - d.length = 0 by omega,
        (active i hi).1]
      rfl
    · rw [(other i hi).1, ← h.bits i]
      change _ = (d ++ b::xs)[i.val]?
      by_cases lt : i.val < d.length
      · rw [List.getElem?_append_left lt,List.getElem?_append_left lt]
      · rw [List.getElem?_append_right (by omega),List.getElem?_append_right (by omega)]
        cases he : i.val - d.length with
        | zero => omega
        | succ j => rfl
  · intro i
    simp only [← pos i]
    by_cases hi : (prev i).val = d.length
    · rw [if_pos hi, (active _ hi).2]
      simp only [tick]
      split <;> rfl
    · rw [if_neg hi, (other _ hi).2]

theorem firstArrival (n : Nat) (hn : 3 ≤ n) :
    iter update (n*(2^n-1)) (initial n false) = initial n true ∧
    ∀ t, iter update t (initial n false) = initial n true → n*(2^n-1) ≤ t := by
  have pos : 0 < n := by omega
  have rep (t : Nat) : Rep (iter tick t (start n)) (iter update t (initial n false)) := by
    induction t with
    | zero => exact initRep n pos false
    | succ t ih => exact updateRep ih
  obtain ⟨reach,lo⟩ := Witness.Clock.firstArrival n pos
  constructor
  · have r := rep (n*(2^n-1))
    rw [reach] at r
    exact eqConfig r (initRep n pos true)
  · intro t h
    have r := rep t
    rw [h] at r
    exact lo t (eqGoal pos r)

#print axioms firstArrival

def counterOrbit (n : Nat) (hn : 3 ≤ n) : Bridge.Orbit (source n) (n*(2^n-1)) :=
  orbit n hn (firstArrival n hn).2

theorem counterAccepted (n : Nat) (hn : 3 ≤ n) :
    SyncCompiler.Inc ((counterOrbit n hn).path (n*(2^n-1))) (source n).good :=
  (path_goal n _).mpr (firstArrival n hn).1

theorem sourceCosts (n : Nat) (hn : 3 ≤ n) :
    let L := n*(2^n-1)
    let a := source n
    (SyncCompiler.Inc (a.value (Upper.perfect L)) a.good ∧
      (Upper.perfect L).h = L ∧ (Upper.perfect L).k = 2^L) ∧
    (∀ u, SyncCompiler.Inc (a.value u) a.good → L ≤ u.h ∧ 2^L ≤ u.k) := by
  dsimp only
  obtain ⟨eq,costs⟩ := Upper.fullTree _ (counterOrbit n hn) (n*(2^n-1))
  rw [eq]
  exact ⟨⟨counterAccepted n hn,costs⟩,Upper.sourceCost _ (counterOrbit n hn)⟩

/-- Both exact costs on the specified operation table. Each assignment
    gives independent inputs to all occurrences of the leaf symbol. -/
theorem exactCounter (n : Nat) (hn : 3 ≤ n) :
    let L := n*(2^n-1)
    let a := source n
    ((∃ z, ∀ i, a.evaluate (Upper.witness L) i = z) ∧
      (Upper.witness L).h = 4*L+6 ∧ (Upper.witness L).k = 2^(2*L+6)) ∧
    (∀ t, (∃ z, ∀ i, a.evaluate t i = z) → 4*L+6 ≤ t.h ∧ 2^(2*L+6) ≤ t.k) := by
  dsimp only
  simp only [(source n).constantIff]
  exact Upper.exactCosts _ (counterOrbit n hn) (counterAccepted n hn)

#print axioms sourceCosts
#print axioms exactCounter
end Synchronization.ClockLink
