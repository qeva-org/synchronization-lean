import Std

/-!
Structural parts of Sections 3 and 4. The tree proofs concern ordinary
finite trees. The table hypotheses are explicit arguments. Clock proves
first arrival for a serialized legal tape. The connection to the full
set-valued table is a separate mathematical argument.
-/
namespace Synchronization.Witness

def iter {X : Type} (F : X → X) : Nat → X → X
  | 0, x => x
  | r+1, x => F (iter F r x)

theorem iter_right {X : Type} (F : X → X) (x : X) (k : Nat) :
    iter F k (F x) = iter F (k+1) x := by
  induction k with
  | zero => rfl
  | succ k ih => exact congrArg F ih

/-! Source trees. Clean is needed only on reachable values.
    For the counter, use the type of covering subsets for X. -/

inductive Source where
  | e
  | g (l r : Source)

namespace Source
def ht : Source → Nat
  | e => 0
  | g l r => 1 + max (ht l) (ht r)
def lf : Source → Nat
  | e => 1
  | g l r => lf l + lf r
def value {X : Type} (C : X) (ψ : X → X → X) : Source → X
  | e => C
  | g l r => ψ (value C ψ l) (value C ψ r)

def perfect : Nat → Source
  | 0 => e
  | r+1 => g (perfect r) (perfect r)

variable {X : Type} (C G : X) (ψ : X → X → X) (F : X → X)
  (clean : X → Prop)

/-- At a clean node, k is the number of further updates to the root.
    At least d more levels are required below the node whenever d+k ≤ L. -/
theorem lower (L : Nat)
    (first : ∀ j, iter F j C = G → L ≤ j)
    (rigid : ∀ x y, clean (ψ x y) → clean x ∧ x = y ∧ ψ x y = F x)
    (t : Source) (d k : Nat) (budget : d + k ≤ L)
    (safe : clean (value C ψ t)) (endAt : iter F k (value C ψ t) = G) :
    d ≤ ht t ∧ 2^d ≤ lf t := by
  induction t generalizing d k with
  | e =>
    have hk := first k endAt
    have hd : d = 0 := by omega
    simp [hd, ht, lf]
  | g l r il ir =>
    simp only [value] at safe endAt
    obtain ⟨cl, eq, step⟩ := rigid _ _ safe
    rw [step, iter_right] at endAt
    have cr : clean (value C ψ r) := eq ▸ cl
    have atR : iter F (k+1) (value C ψ r) = G := eq ▸ endAt
    cases d with
    | zero =>
      have pos (s : Source) : 1 ≤ lf s := by
        induction s with
        | e => exact Nat.le_refl 1
        | g a b i j => simp only [lf]; omega
      exact ⟨Nat.zero_le _, pos _⟩
    | succ d =>
      obtain ⟨hl, ml⟩ := il d (k+1) (by omega) cl endAt
      obtain ⟨hr, mr⟩ := ir d (k+1) (by omega) cr atR
      simp only [ht, lf, Nat.pow_succ]
      omega

theorem upper (L : Nat) (reach : iter F L C = G)
    (square : ∀ k, ψ (iter F k C) (iter F k C) = iter F (k+1) C) :
    value C ψ (perfect L) = G ∧ ht (perfect L) = L ∧ lf (perfect L) = 2^L := by
  rw [← reach]
  clear reach
  induction L with
  | zero => simp [perfect, value, ht, lf, iter]
  | succ r ih =>
    simp only [perfect, value, ht, lf, ih.1, ih.2.1, ih.2.2, square r, Nat.pow_succ]
    refine ⟨trivial, ?_⟩
    omega
end Source

/-! The syntax of the target witness is fully specified. -/

inductive Term where
  | x
  | w (t : Term)
  | f (s t : Term)

namespace Term
def ht : Term → Nat
  | x => 0
  | w t => 1 + ht t
  | f l r => 1 + max (ht l) (ht r)
def lf : Term → Nat
  | x => 1
  | w t => lf t
  | f l r => lf l + lf r

def sq (t : Term) := f t t
def init3 := sq (sq (sq x))
def pair : Nat → Term × Term
  | 0 => (sq init3, sq (w init3))
  | r+1 =>
    let (a,b) := pair r
    (f a b, f (w a) (w b))

def finalTree (L : Nat) := sq (sq (pair (2*L)).1)

theorem costs (r : Nat) :
    ht (pair r).1 = 4 + 2*r ∧ ht (pair r).2 = 5 + 2*r ∧
    lf (pair r).1 = 2^(r+4) ∧ lf (pair r).2 = 2^(r+4) := by
  induction r with
  | zero => decide
  | succ r ih =>
    obtain ⟨ha, hb, ma, mb⟩ := ih
    rw [show r + 1 + 4 = (r + 4) + 1 by omega, Nat.pow_succ]
    simp only [pair, ht, lf, ha, hb, ma, mb]
    omega

theorem final_costs (L : Nat) :
    ht (finalTree L) = 4*L+6 ∧ lf (finalTree L) = 2^(2*L+6) := by
  obtain ⟨ha, _, ma, _⟩ := costs (2*L)
  rw [show 2*L+6 = ((2*L+4)+1)+1 by omega, Nat.pow_succ, Nat.pow_succ]
  simp only [finalTree, sq, ht, lf, ha, ma]
  omega

/-- Wl and Wr encode clean pairs as supports. The hypotheses are
    initialization, mixed products, arrival and the last two squares. -/
theorem final_value {X S : Type} (C G : X) (F : X → X)
    (ev : Term → S) (Wl Wr : X → X → S) (out : S)
    (seedL : ev (pair 0).1 = Wl C C) (seedR : ev (pair 0).2 = Wr C C)
    (mix : ∀ a b x y, ev a = Wl x y → ev b = Wr x y →
      ev (f a b) = Wl (F y) x ∧ ev (f (w a) (w b)) = Wr (F y) x)
    (finish : ∀ t, ev t = Wl G G → ev (sq (sq t)) = out)
    (L : Nat) (reach : iter F L C = G) : ev (finalTree L) = out := by
  have rounds (r : Nat) :
      ev (pair (2*r)).1 = Wl (iter F r C) (iter F r C) ∧
      ev (pair (2*r)).2 = Wr (iter F r C) (iter F r C) := by
    induction r with
    | zero => exact ⟨seedL, seedR⟩
    | succ r ih =>
      have half := mix _ _ _ _ ih.1 ih.2
      have both := mix _ _ _ _ half.1 half.2
      rw [show 2*(r+1) = 2*r + 1 + 1 by omega]
      exact both
  apply finish
  rw [(rounds L).1, reach]
end Term

/-! Padding. Sum.inl means old and Sum.inr means clone. The support
    predicate computes the Cartesian product at each binary node. -/
namespace Padding
open Term
variable {A B : Type}
def supp (f : A → A → A) (w : A → A) : Term → A → Prop
  | .x, _ => True
  | .w t, a => ∃ b, supp f w t b ∧ w b = a
  | .f l r, a => ∃ b c, supp f w l b ∧ supp f w r c ∧ f b c = a

def single (P : A → Prop) := ∃ a, P a ∧ ∀ b, P b → b = a

def project (a : A) : A ⊕ B → A
  | .inl old => old
  | .inr _ => a
def bin (f : A → A → A) (a : A) (x y : A ⊕ B) : A ⊕ B :=
  .inl (f (project a x) (project a y))
def un (w : A → A) : A ⊕ B → A ⊕ B
  | .inl old => .inl (w old)
  | .inr y => .inr y

variable (f : A → A → A) (w : A → A) (a : A)
local notation "Old" => supp f w
local notation "New" => supp (bin (B := B) f a) (un w)

theorem liftOld (t : Term) (x : A) (hx : Old t x) : New t (.inl x) := by
  induction t generalizing x with
  | x => trivial
  | w s ih =>
    obtain ⟨b, hb, rfl⟩ := hx
    exact ⟨.inl b, ih b hb, rfl⟩
  | f l r il ir =>
    obtain ⟨b, c, hb, hc, rfl⟩ := hx
    exact ⟨.inl b, .inl c, il b hb, ir c hc, rfl⟩

theorem projectNew (fix : w a = a) (t : Term) (y : A ⊕ B) (hy : New t y) :
    Old t (project a y) := by
  induction t generalizing y with
  | x => trivial
  | w s ih =>
    obtain ⟨b, hb, rfl⟩ := hy
    refine ⟨project a b, ih b hb, ?_⟩
    cases b with
    | inl x => rfl
    | inr x => exact fix
  | f l r il ir =>
    obtain ⟨b, c, hb, hc, rfl⟩ := hy
    exact ⟨project a b, project a c, il b hb, ir c hc, rfl⟩

theorem cloneFull (onto : ∀ x, ∃ y, w y = x)
    (t : Term) (b : B) (hb : New t (.inr b)) : ∀ x, Old t x := by
  induction t generalizing b with
  | x => intro x; trivial
  | w s ih =>
    obtain ⟨z, hz, he⟩ := hb
    cases z with
    | inl y => cases he
    | inr c =>
      intro x
      obtain ⟨y, hy⟩ := onto x
      exact ⟨y, ih c hz y, hy⟩
  | f l r _ _ =>
    obtain ⟨_, _, _, _, he⟩ := hb
    cases he

/-- Every shape is preserved. Surjectivity suffices in place of bijectivity. -/
theorem sameShapes (fix : w a = a) (onto : ∀ x, ∃ y, w y = x)
    (two : ∃ x y : A, x ≠ y) (t : Term) :
    single (New t) ↔ single (Old t) := by
  constructor
  · rintro ⟨u, hu, unique⟩
    refine ⟨project a u, projectNew f w a fix t u hu, ?_⟩
    intro b hb
    exact congrArg (project a) (unique (.inl b) (liftOld f w a t b hb))
  · rintro ⟨u, hu, unique⟩
    refine ⟨.inl u, liftOld f w a t u hu, ?_⟩
    intro z hz
    cases z with
    | inl b => exact congrArg Sum.inl (unique b (projectNew f w a fix t (.inl b) hz))
    | inr b =>
      have allOld := cloneFull f w a onto t b hz
      obtain ⟨x, y, hxy⟩ := two
      exact False.elim (hxy ((unique x (allOld x)).trans (unique y (allOld y)).symm))

theorem count (N : Nat) (h : 62 ≤ N) :
    let n := (N-8)/18
    let r := N-(18*n+8)
    3 ≤ n ∧ r ≤ 17 ∧ N = 3*(6*n+2)+2+r ∧ N ≤ 18*n+25 ∧ 18*n+8 ≤ N := by
  dsimp
  omega
end Padding

/-! A concrete serialized representation of legal configurations.
    Done and todo split the bit list after the token. At the last cell
    the split wraps to the beginning. True in the carry field means carry,
    false means idle. The trigger forces a fresh increment at cell zero. -/
namespace Clock
def value : List Bool → Nat
  | [] => 0
  | b :: xs => b.toNat + 2 * value xs

def add : List Bool → Bool → List Bool × Bool
  | [], c => ([], c)
  | b :: xs, c =>
    let t := add xs (b && c)
    ((b ^^ c) :: t.1, t.2)

theorem digits (xs : List Bool) (c : Bool) :
    (add xs c).1.length = xs.length ∧
    value (add xs c).1 + 2^xs.length * (add xs c).2.toNat =
    value xs + c.toNat := by
  induction xs generalizing c with
  | nil => simp [value, add]
  | cons b xs ih =>
    obtain ⟨len, eq⟩ := ih (b && c)
    simp only [add, List.length_cons, value, len, Nat.pow_succ, Nat.mul_comm _ 2,
      Nat.mul_assoc]
    cases b <;> cases c <;> simp_all [Bool.toNat] <;> omega

theorem maxValue (xs : List Bool) :
    value xs < 2^xs.length ∧
    (value xs + 1 = 2^xs.length → xs = List.replicate xs.length true) := by
  induction xs with
  | nil => simp [value]
  | cons b xs ih =>
    simp only [value, List.length_cons, Nat.pow_succ, List.replicate_succ]
    cases b with
    | false => rw [show false.toNat = 0 by rfl]; omega
    | true =>
      rw [show true.toNat = 1 by rfl]
      exact ⟨by omega, fun he => congrArg (List.cons true) (ih.2 (by omega))⟩

theorem zeros (n : Nat) : value (List.replicate n false) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, value, ih]

structure Tape where
  done : List Bool
  todo : List Bool
  carry : Bool

def trigger (d : List Bool) (c : Bool) := if d = [] then true else c

def tick : Tape → Tape
  | ⟨d, [], c⟩ => ⟨d, [], c⟩
  | ⟨d, b::xs, c⟩ =>
    let k := trigger d c
    let out := d ++ [b ^^ k]
    if xs = [] then ⟨[], out, b && k⟩ else ⟨out, xs, b && k⟩

theorem lap (d xs : List Bool) (c : Bool) (ne : xs ≠ []) :
    iter tick xs.length ⟨d,xs,c⟩ =
      ⟨[], d ++ (add xs (trigger d c)).1, (add xs (trigger d c)).2⟩ := by
  induction xs generalizing d c with
  | nil => contradiction
  | cons b xs ih =>
    cases xs with
    | nil => simp [iter, tick, add]
    | cons a ys =>
      rw [List.length_cons, ← iter_right]
      simp only [tick, List.cons_ne_nil, if_false]
      rw [ih _ _ (List.cons_ne_nil _ _)]
      have ht (z k : Bool) : trigger (d ++ [z]) k = k := by simp [trigger]
      simp [ht, add]

theorem partLap (j : Nat) (d xs : List Bool) (c : Bool)
    (hj : j < xs.length) :
    (iter tick j ⟨d,xs,c⟩).done.length = d.length + j := by
  induction j generalizing d xs c with
  | zero => rfl
  | succ j ih =>
    cases xs with
    | nil => simp at hj
    | cons b xs =>
      have h : j < xs.length := by simpa using hj
      have ne : xs ≠ [] := by intro he; simp [he] at h
      rw [← iter_right]
      simp only [tick, ne, if_false]
      rw [ih _ _ _ h, List.length_append]
      simp only [List.length_singleton]; omega

theorem iter_add {X : Type} (F : X → X) (x : X) (a b : Nat) :
    iter F (a+b) x = iter F b (iter F a x) := by
  induction b with
  | zero => rfl
  | succ b ih => exact congrArg F ih

def goal (n : Nat) : Tape := ⟨[], List.replicate n true, false⟩

theorem ones (n : Nat) : value (List.replicate n true) + 1 = 2^n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ, value, Nat.pow_succ, show true.toNat = 1 by rfl]
    omega

theorem remaining (n : Nat) (hn : 0 < n) (xs : List Bool)
    (len : xs.length = n) (r : Nat) (hr : value xs + r + 1 = 2^n) :
    iter tick (n*r) ⟨[], xs, false⟩ = goal n ∧
    ∀ t, iter tick t ⟨[], xs, false⟩ = goal n → n*r ≤ t := by
  induction r generalizing xs with
  | zero =>
    have h := (maxValue xs).2 (by simpa [len] using hr)
    rw [len] at h
    simp [h, iter, goal]
  | succ r ih =>
    have ne : xs ≠ [] := by intro h; simp [h] at len; omega
    obtain ⟨hlen, eq⟩ := digits xs true
    rw [len, show true.toNat = 1 by rfl] at eq
    have idle : (add xs true).2 = false := by
      cases h : (add xs true).2 with
      | false => rfl
      | true =>
        rw [h, show true.toNat = 1 by rfl, Nat.mul_one] at eq
        omega
    rw [idle, show false.toNat = 0 by rfl, Nat.mul_zero] at eq
    obtain ⟨reach, lower⟩ := ih (add xs true).1 (hlen.trans len) (by omega)
    have hstep : iter tick n ⟨[],xs,false⟩ = ⟨[], (add xs true).1, false⟩ := by
      have h := lap [] xs false ne
      rw [len, show trigger [] false = true by rfl, idle] at h
      exact h
    rw [Nat.mul_succ, Nat.add_comm (n*r) n]
    constructor
    · rw [iter_add, hstep, reach]
    · intro t hit
      by_cases h : t < n
      · have hd := partLap t [] xs false (by omega)
        rw [hit] at hd
        simp [goal] at hd
        have ht : t = 0 := by omega
        have same : xs = List.replicate n true := by
          rw [ht] at hit
          exact congrArg Tape.todo hit
        rw [same] at hr
        have hmax := ones n
        omega
      · have ht : t = n + (t-n) := by omega
        rw [ht, iter_add, hstep] at hit
        have hlow := lower _ hit
        omega

def start (n : Nat) : Tape := ⟨[],List.replicate n false,false⟩

/-- Any positive number of cells works for the serialized dynamics.
    The constraint n ≥ 3 is used by the unordered pair implementation. -/
theorem firstArrival (n : Nat) (hn : 0 < n) :
    iter tick (n*(2^n-1)) (start n) = goal n ∧
    ∀ t, iter tick t (start n) = goal n → n*(2^n-1) ≤ t := by
  apply remaining n hn _ (List.length_replicate ..)
  rw [zeros]
  have pos : 0 < 2^n := Nat.pow_pos (by decide)
  omega
end Clock
end Synchronization.Witness
