import Rigidity

/-! Explicit two-sided numberings of all base, target and padded states. -/
namespace Synchronization.Count
open Rigidity SyncCompiler.Source
variable {n r : Nat}

structure Numbering (α : Type) (N : Nat) where
  label : α → Fin N
  read : Fin N → α
  read_label : ∀ x, read (label x) = x
  label_read : ∀ i, label (read i) = i

def code : Option Digit → Fin 6
  | some (.plain false) => 0
  | some (.plain true) => 1
  | some (.idle false) => 2
  | some (.idle true) => 3
  | some .carry => 4
  | none => 5

def digit (x : Fin 6) : Option Digit :=
  match x.val with
  | 0 => some (.plain false)
  | 1 => some (.plain true)
  | 2 => some (.idle false)
  | 3 => some (.idle true)
  | 4 => some .carry
  | _ => none

theorem code_digit : ∀ x : Fin 6, code (digit x) = x := by decide

theorem digit_code (d : Option Digit) : digit (code d) = d := by
  cases d with
  | none => rfl
  | some d =>
    cases d with
    | plain b | idle b => cases b <;> rfl
    | carry => rfl

def slotIndex : State n → Fin (6*n+2)
  | .cell i d => ⟨6*i.val + (code d).val, by omega⟩
  | .neutral b => ⟨6*n + b.toNat, by cases b <;> simp [Bool.toNat] <;> omega⟩

def readSlot (j : Fin (6*n+2)) : State n :=
  if h : j.val < 6*n then
    .cell ⟨j.val / 6,by omega⟩ (digit ⟨j.val % 6,by omega⟩)
  else .neutral (decide (6*n < j.val))

def base (n : Nat) : Numbering (State n) (6*n+2) where
  label := slotIndex
  read := readSlot
  read_label := by
    intro x
    cases x with
    | cell i d =>
      simp only [slotIndex,readSlot]
      split
      · congr 1
        · apply Fin.ext
          simp only
          omega
        · have h : (⟨(6*i.val+(code d).val)%6,by omega⟩ : Fin 6) = code d :=
            Fin.ext (by simp only; omega)
          rw [h,digit_code]
      · omega
    | neutral b =>
      cases b <;> simp [slotIndex,readSlot,Bool.toNat]
  label_read := by
    intro j
    apply Fin.ext
    unfold readSlot
    split
    · simp only [slotIndex, code_digit]
      omega
    · simp only [slotIndex]
      by_cases h : 6*n < j.val
      · simp [h,Bool.toNat]
        omega
      · simp [h,Bool.toNat]
        omega

def atomIndex : Atom (State n) → Fin (18*n+8)
  | .p => ⟨0,by omega⟩
  | .q => ⟨1,by omega⟩
  | .D x => ⟨2+(base n |>.label x).val,by omega⟩
  | .L x => ⟨2+(6*n+2)+(base n |>.label x).val,by omega⟩
  | .R x => ⟨2+2*(6*n+2)+(base n |>.label x).val,by omega⟩

def readAtom (j : Fin (18*n+8)) : Atom (State n) :=
  if j.val = 0 then .p
  else if j.val = 1 then .q
  else if hl : j.val < 2+(6*n+2) then .D ((base n).read ⟨j.val-2,by omega⟩)
  else if hr : j.val < 2+2*(6*n+2) then .L ((base n).read ⟨j.val-(2+(6*n+2)),by omega⟩)
  else .R ((base n).read ⟨j.val-(2+2*(6*n+2)),by omega⟩)

def target (n : Nat) : Numbering (Atom (State n)) (18*n+8) where
  label := atomIndex
  read := readAtom
  read_label := by
    intro x
    cases x with
    | p => rfl
    | q => rfl
    | D x | L x | R x =>
      have h := (base n).read_label x
      simp only [atomIndex,readAtom]
      repeat' split
      all_goals first | omega | (congr 1; exact Eq.trans (congrArg (base n).read (Fin.ext (by simp only; omega))) h)
  label_read := by
    intro j
    apply Fin.ext
    unfold readAtom
    repeat' split
    all_goals simp only [atomIndex,Numbering.label_read] <;> omega

#print axioms target

def padded (n r : Nat) : Numbering (Atom (State n) ⊕ Fin r) (18*n+8+r) where
  label := fun x => match x with
    | .inl s => ⟨((target n).label s).val,by omega⟩
    | .inr i => ⟨18*n+8+i.val,by omega⟩
  read j := if h : j.val < 18*n+8 then .inl ((target n).read ⟨j.val,h⟩)
            else .inr ⟨j.val-(18*n+8),by omega⟩
  read_label := by
    intro x
    cases x with
    | inl s =>
      simp only [dif_pos ((target n).label s).isLt]
      exact congrArg Sum.inl ((target n).read_label s)
    | inr i =>
      simp only
      split
      · omega
      · congr 1
        exact Fin.ext (by simp only; omega)
  label_read := by
    intro j
    apply Fin.ext
    by_cases h : j.val < 18*n+8
    · simp only [dif_pos h,Numbering.label_read]
    · simp only [dif_neg h]
      omega

/-- The slot order puts the neutral slot last, exactly as in the paper. -/
def slotRank : Slot n → Nat
  | none => n
  | some i => i.val

theorem slot_order (i j : Slot n) :
    slotRank (Rigidity.meet i j) = min (slotRank i) (slotRank j) := by
  cases i <;> cases j <;> simp only [Rigidity.meet,slotRank]
  all_goals try omega
  rename_i a b
  by_cases h : a.val ≤ b.val <;> simp [h] <;> omega

theorem slot_injective (i j : Slot n) (h : slotRank i = slotRank j) : i = j := by
  cases i <;> cases j <;> simp only [slotRank] at h
  all_goals first | rfl | omega | exact congrArg some (Fin.ext h)

#print axioms padded
#print axioms slot_order
end Synchronization.Count
