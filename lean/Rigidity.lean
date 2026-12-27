import Bridge
import Witness

/-!
The five ordinary states and poison in each cell of the counter (Lemma 3.2).
A missing slot index denotes the neutral slot. No legality assumptions, such
as a unique token, are used for rigidity or the simultaneous update.
-/
namespace Synchronization.Rigidity
open SyncCompiler SyncCompiler.Source
variable {n : Nat}

inductive Digit where
  | plain (b : Bool)
  | idle (b : Bool)
  | carry
  deriving DecidableEq

def Digit.bit : Digit → Bool
  | .plain b | .idle b => b
  | .carry => false

def incr (b : Bool) : Digit := if b then .carry else .idle true

def advance (i : Fin n) (d u : Digit) : Digit :=
  match u with
  | .plain _ => .plain d.bit
  | .idle _ => if i.val = 0 then incr d.bit else .idle d.bit
  | .carry => incr d.bit

def prev (i : Fin n) : Fin n :=
  ⟨if i.val = 0 then n-1 else i.val-1, by split <;> omega⟩

abbrev Config (n : Nat) := Fin n → Digit

def update (q : Config n) : Config n := fun i => advance i (q i) (q (prev i))

def initial (n : Nat) (b : Bool) : Config n :=
  fun i => if i.val = n-1 then .idle b else .plain b

inductive State (n : Nat) where
  | cell (i : Fin n) (d : Option Digit)
  | neutral (bad : Bool)

abbrev Slot (n : Nat) := Option (Fin n)

def slot : State n → Slot n
  | .cell i _ => some i
  | .neutral _ => none

def point (q : Config n) : Slot n → State n
  | some i => .cell i (some (q i))
  | none => .neutral false

def poison : Slot n → State n
  | some i => .cell i none
  | none => .neutral true

def conf (q : Config n) : SyncCompiler.Sub (State n)
  | .cell i d => d = some (q i)
  | .neutral b => b = false

def meet : Slot n → Slot n → Slot n
  | none, y => y
  | x, none => x
  | some i, some j => some (if i.val ≤ j.val then i else j)

def neighbor (i : Fin n) : Option Digit → Option Digit → State n
  | some d, some e => .cell i (some (advance i d e))
  | _, _ => .cell i none

def psi : State n → State n → State n
  | .neutral b, .neutral c => .neutral (b || c)
  | .cell i d, .cell j e =>
      if i = j then
        if d = e ∧ d ≠ none then .neutral false else .cell i none
      else if prev i = j then neighbor i d e
      else if prev j = i then neighbor j e d
      else .neutral false
  | _, _ => .neutral false

def source (n : Nat) : Source where
  B := State n
  I := Slot n
  first := none
  slot := slot
  c := point (initial n false)
  poison := poison
  sc := by intro i; cases i <;> rfl
  sp := by intro i; cases i <;> rfl
  good := conf (initial n true)
  bad := by intro i; cases i <;> simp [conf,poison]
  meet := meet
  idem := by intro i; cases i <;> simp [meet]
  ν x y := some (psi x y)

theorem prev_ne (hn : 3 ≤ n) (i : Fin n) : prev i ≠ i := by
  intro eq
  have h := congrArg Fin.val eq
  simp only [prev] at h
  split at h <;> omega

theorem no_two_cycle (hn : 3 ≤ n) (i j : Fin n) (h : prev i = j) :
    prev j ≠ i := by
  intro eq
  have h1 := congrArg Fin.val h
  have h2 := congrArg Fin.val eq
  simp only [prev] at h1 h2
  split at h1 <;> split at h2 <;> omega

theorem meet_symm (i j : Slot n) : meet i j = meet j i := by
  cases i <;> cases j <;> simp only [meet]
  split <;> split <;> first | rfl | congr 1; omega | omega

theorem symmetric (hn : 3 ≤ n) (x y : State n) : psi x y = psi y x := by
  cases x with
  | neutral b =>
    cases y with
    | neutral c => simp [psi,Bool.or_comm]
    | cell => rfl
  | cell i d =>
    cases y with
    | neutral => rfl
    | cell j e =>
      by_cases h : i = j
      · subst j
        by_cases h' : d = e
        · rw [h']
        · simp [psi,h',Ne.symm h']
      · simp only [psi, if_neg h, if_neg (Ne.symm h)]
        by_cases p : prev i = j
        · simp [p,no_two_cycle hn i j p]
        · simp [p]

theorem same_slot {x y : State n} (hs : slot x = slot y) (hne : x ≠ y) :
    psi x y = poison (slot x) := by
  cases x <;> cases y <;> simp only [slot] at hs
  · rename_i i d j e
    have he : i = j := Option.some.inj hs
    subst j
    have ht : d ≠ e := fun h => hne (by rw [h])
    simp [psi,ht,slot,poison]
  · contradiction
  · contradiction
  · rename_i b c
    cases b <;> cases c <;> first | rfl | exact False.elim (hne rfl)

theorem left_poison (i : Slot n) (x : State n) (h : slot x = i) :
    psi (poison i) x = poison i := by
  subst i
  cases x <;> simp [slot,poison,psi]

theorem pick_cell {X} (c : (source n).Cover X) (i : Fin n) :
    ∃ d, X (.cell i d) := by
  obtain ⟨x,h,hx⟩ := c (some i)
  change slot x = some i at hx
  cases x with
  | cell j d =>
    have he : j = i := Option.some.inj hx
    subst j
    exact ⟨d,h⟩
  | neutral => contradiction

theorem pick_neutral {X} (c : (source n).Cover X) :
    ∃ b, X (.neutral b) := by
  obtain ⟨x,h,hx⟩ := c none
  change slot x = none at hx
  cases x with
  | cell => contradiction
  | neutral b => exact ⟨b,h⟩

theorem laws (hn : 3 ≤ n) : (source n).Laws := by
  constructor
  · intro X Y cx cy i
    change Slot n at i
    cases i with
    | none =>
      obtain ⟨b,hb⟩ := pick_neutral cx
      obtain ⟨c,hc⟩ := pick_neutral cy
      exact ⟨.neutral (b || c),⟨_,_,hb,hc,rfl⟩,rfl⟩
    | some i =>
      obtain ⟨d,hd⟩ := pick_cell cx i
      obtain ⟨e,he⟩ := pick_cell cy (prev i)
      refine ⟨neighbor i d e, ⟨_,_,hd,he,?_⟩, ?_⟩
      · change some (psi _ _) = _
        simp [psi,Ne.symm (prev_ne hn i)]
        rfl
      · cases d <;> cases e <;> rfl
  · intro X Y cx cy i hp
    cases hp with
    | inl h =>
      obtain ⟨y,hy,sy⟩ := cy i
      exact ⟨_,_,h,hy,congrArg some (left_poison i y sy)⟩
    | inr h =>
      obtain ⟨x,hx,sx⟩ := cx i
      exact ⟨_,_,hx,h,congrArg some ((symmetric hn x _).trans (left_poison i x sx))⟩

theorem equal_in_slot {X Y : SyncCompiler.Sub (State n)}
    (c : (source n).Clean ((source n).image X Y))
    {x y} (hx : X x) (hy : Y y) (hs : slot x = slot y) : x = y := by
  apply Classical.byContradiction
  intro h
  exact c (slot x) ⟨x,y,hx,hy,congrArg some (same_slot hs h)⟩

theorem rigid {X Y : SyncCompiler.Sub (State n)}
    (cx : (source n).Cover X) (cy : (source n).Cover Y)
    (c : (source n).Clean ((source n).image X Y)) : X = Y := by
  funext x
  apply propext
  constructor
  · intro hx
    obtain ⟨y,hy,h⟩ := cy (slot x)
    rw [equal_in_slot c hx hy h.symm]
    exact hy
  · intro hy
    obtain ⟨y,hx,h⟩ := cx (slot x)
    rw [← equal_in_slot c hx hy h]
    exact hx

/-- A clean image on covering sets forces the very same configuration
    on both sides. This includes the neutral slot. -/
theorem clean_inputs (hn : 3 ≤ n) {X Y : SyncCompiler.Sub (State n)}
    (cx : (source n).Cover X) (cy : (source n).Cover Y)
    (c : (source n).Clean ((source n).image X Y)) :
    ∃ q : Config n, X = conf q ∧ Y = conf q := by
  have h := rigid cx cy c
  subst Y
  have cleanX : (source n).Clean X :=
    fun i hi => c i ((laws hn).persist cx cx i (.inl hi))
  have cell : ∀ i : Fin n, ∃ d : Digit, X (.cell i (some d)) := by
    intro i
    obtain ⟨d,hd⟩ := pick_cell cx i
    cases d with
    | none => exact False.elim (cleanX (some i) hd)
    | some d => exact ⟨d,hd⟩
  let q : Config n := fun i => Classical.choose (cell i)
  have hq : ∀ i, X (.cell i (some (q i))) :=
    fun i => Classical.choose_spec (cell i)
  have hz : X (.neutral false) := by
    obtain ⟨b,hb⟩ := pick_neutral cx
    cases b with
    | true => exact False.elim (cleanX none hb)
    | false => exact hb
  have he : X = conf q := by
    funext x
    apply propext
    cases x with
    | cell i d =>
      constructor
      · intro hx
        have eq := equal_in_slot c hx (hq i) rfl
        exact (State.cell.inj eq).2
      · intro hd
        change d = some (q i) at hd
        rw [hd]
        exact hq i
    | neutral b =>
      constructor
      · intro hx
        exact State.neutral.inj (equal_in_slot c hx hz rfl)
      · intro hb
        change b = false at hb
        rw [hb]
        exact hz
  exact ⟨q,he,he⟩

theorem update_closed (q : Config n) {x y : State n}
    (hx : conf q x) (hy : conf q y) : conf (update q) (psi x y) := by
  cases x with
  | neutral b =>
    change b = false at hx
    subst b
    cases y with
    | neutral c => exact hy
    | cell => rfl
  | cell i d =>
    change d = some (q i) at hx
    subst d
    cases y with
    | neutral => rfl
    | cell j e =>
      change e = some (q j) at hy
      subst e
      by_cases h : i = j
      · subst j
        simp [psi,conf]
      · simp only [psi,if_neg h]
        split
        · rename_i eq
          subst j
          rfl
        · split
          · rename_i eq
            subst i
            rfl
          · rfl

theorem update_eq (hn : 3 ≤ n) (q : Config n) :
    (source n).image (conf q) (conf q) = conf (update q) := by
  funext z
  apply propext
  constructor
  · rintro ⟨x,y,hx,hy,h⟩
    change some (psi x y) = some z at h
    rw [← Option.some.inj h]
    exact update_closed q hx hy
  · intro hz
    change State n at z
    cases z with
    | neutral b =>
      change b = false at hz
      subst b
      exact ⟨.neutral false,.neutral false,rfl,rfl,rfl⟩
    | cell i d =>
      change d = some (update q i) at hz
      subst d
      refine ⟨.cell i (some (q i)), .cell (prev i) (some (q (prev i))),rfl,rfl,?_⟩
      change some (psi _ _) = _
      simp [psi,Ne.symm (prev_ne hn i)]
      rfl

theorem config_inclusion (q r : Config n) :
    Inc (conf q) (conf r) ↔ q = r := by
  constructor
  · intro h
    funext i
    exact Option.some.inj (h (x := .cell i (some (q i))) rfl)
  · rintro rfl
    exact fun _ h => h

theorem seed (n : Nat) : conf (initial n false) = (source n).C := by
  funext z
  apply propext
  constructor
  · intro hz
    cases z with
    | neutral b =>
      change b = false at hz
      subst b
      exact ⟨none,rfl⟩
    | cell i d =>
      change d = some (initial n false i) at hz
      subst d
      exact ⟨some i,rfl⟩
  · rintro ⟨i,rfl⟩
    change Slot n at i
    cases i <;> rfl

def path (n j : Nat) := conf (Witness.iter update j (initial n false))

theorem path_step (hn : 3 ≤ n) (j : Nat) :
    (source n).image (path n j) (path n j) = path n (j+1) :=
  update_eq hn _

theorem path_goal (n j : Nat) :
    Inc (path n j) (source n).good ↔
    Witness.iter update j (initial n false) = initial n true :=
  config_inclusion _ _

def orbit (n : Nat) (hn : 3 ≤ n)
    (first : ∀ j, Witness.iter update j (initial n false) = initial n true →
      n*(2^n-1) ≤ j) :
    Bridge.Orbit (source n) (n*(2^n-1)) where
  positive := by
    have h : 1 < 2^n := Nat.one_lt_two_pow (by omega)
    exact Nat.mul_pos (by omega) (by omega)
  laws := laws hn
  path := path n
  start := seed n
  next := path_step hn
  first := fun j h => first j ((path_goal n j).mp h)
  rigid := rigid

#print axioms laws
#print axioms clean_inputs
#print axioms update_eq
#print axioms orbit
end Synchronization.Rigidity
