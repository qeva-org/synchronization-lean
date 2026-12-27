import Std

/- Sections 5.1–5.3 and 6. All sets below are predicates.
   No complexity lower bound or external hardness theorem is imported. -/
namespace SyncDecision

namespace Normalize

inductive Old (m : Nat) where
  | const : Fin m → Old m
  | branch : Old m → Old m → Old m

inductive Code where
  | e
  | g : Code → Code → Code

inductive State (m : Nat) (α : Type) where
  | root
  | tag (i : Fin m)
  | value (q : α)
  | pair (q r : α)
  | sink

variable {m : Nat} {α : Type}
variable (c : Fin m → α) (b : α → α → α)

def oldEval : Old m → α
  | .const i => c i
  | .branch l r => b (oldEval l) (oldEval r)

/-- root is T_0. The zero-based tag i represents T_(i+1). -/
def step : State m α → State m α → State m α
  | .root, .root => if h : 0 < m then .tag ⟨0,h⟩ else .sink
  | .root, .tag i => if h : i.val+1 < m then .tag ⟨i.val+1,h⟩ else .sink
  | .tag i, .root => .value (c i)
  | .value q, .value r => .pair q r
  | .root, .pair q r => .value (b q r)
  | _, _ => .sink

def eval : Code → State m α
  | .e => .root
  | .g l r => step c b (eval l) (eval r)

def tagTree : Nat → Code
  | 0 => .e
  | n+1 => .g .e (tagTree n)

def encode : Old m → Code
  | .const i => .g (tagTree (i.val+1)) .e
  | .branch l r => .g .e (.g (encode l) (encode r))

theorem tag_correct (n : Nat) (h : n < m) :
    eval c b (tagTree (n+1)) = .tag ⟨n,h⟩ := by
  induction n with
  | zero => simp [tagTree, eval, step, h]
  | succ n ih =>
    rw [tagTree, eval, ih (by omega)]
    simp [eval, step, h]

theorem forward (t : Old m) : eval c b (encode t) = .value (oldEval c b t) := by
  induction t with
  | const i =>
    rw [encode, eval, tag_correct c b i.val i.isLt]
    rfl
  | branch l r il ir => simp [encode, eval, il, ir, step, oldEval]

theorem tag_unique {i j : Nat} (h : tagTree i = tagTree j) : i = j := by
  induction i generalizing j with
  | zero => cases j <;> simp_all [tagTree]
  | succ i ih =>
    cases j with
    | zero => simp [tagTree] at h
    | succ j =>
      exact congrArg Nat.succ (ih (Code.g.inj h).2)

theorem encode_unique {s t : Old m} (h : encode s = encode t) : s = t := by
  induction s generalizing t with
  | const i =>
    cases t with
    | const j =>
      have e := tag_unique (Code.g.inj h).1
      have f : i = j := Fin.ext (Nat.succ.inj e)
      rw [f]
    | branch l r => simp [encode] at h
  | branch l r il ir =>
    cases t with
    | const j => simp [encode] at h
    | branch l' r' =>
      have e := Code.g.inj (Code.g.inj h).2
      rw [il e.1, ir e.2]

def Good : State m α → Code → Prop
  | .root, t => t = .e
  | .tag i, t => t = tagTree (i.val+1)
  | .value q, t => ∃ u, t = encode u ∧ oldEval c b u = q
  | .pair q r, t => ∃ u v, t = .g (encode u) (encode v) ∧
       oldEval c b u = q ∧ oldEval c b v = r
  | .sink, _ => True

theorem grammar (t : Code) : Good c b (eval c b t) t := by
  induction t with
  | e => rfl
  | g l r il ir =>
    rw [eval]
    cases el : eval c b l <;> cases er : eval c b r <;>
      rw [el] at il <;> rw [er] at ir <;> simp only [step, Good] at il ir ⊢
    all_goals try trivial
    · subst l r
      by_cases ha : 0 < m <;> simp [ha,tagTree]
    · subst l r
      rename_i i
      by_cases ha : i.val+1 < m <;> simp [ha,tagTree]
    · obtain ⟨u,v,rfl,rfl,rfl⟩ := ir
      exact ⟨.branch u v, by rw [il]; rfl, rfl⟩
    · rename_i i
      exact ⟨.const i, by rw [il,ir]; rfl, rfl⟩
    · obtain ⟨u,rfl,rfl⟩ := il
      obtain ⟨v,rfl,rfl⟩ := ir
      exact ⟨u,v,rfl,rfl,rfl⟩

/-- For any nonempty common index family, a single accepted code gives a single
    common original tree. There is no component-dependent choice of syntax. -/
theorem common {ι : Type} (head : ι) {Q : ι → Type}
    (constants : ∀ i, Fin m → Q i)
    (op : ∀ i, Q i → Q i → Q i) (final : ∀ i, Q i → Prop) :
    (∃ u : Old m, ∀ i, final i (oldEval (constants i) (op i) u)) ↔
    (∃ t : Code, ∀ i, ∃ q, eval (constants i) (op i) t = .value q ∧ final i q) := by
  constructor
  · rintro ⟨u,hu⟩
    exact ⟨encode u, fun i => ⟨_, forward _ _ _, hu i⟩⟩
  · rintro ⟨t,ht⟩
    obtain ⟨q,hq,_⟩ := ht head
    have hg := grammar (constants head) (op head) t
    rw [hq, Good] at hg
    obtain ⟨u,eu,_⟩ := hg
    refine ⟨u, fun i => ?_⟩
    obtain ⟨r,hr,fr⟩ := ht i
    rw [eu, forward] at hr
    rw [State.value.inj hr]
    exact fr
end Normalize

/- Section 5.2. The slot index includes the neutral slot (take its state type
   to be Unit). None in a slot is its poison. Cross-slot inputs are discarded
   by quantifying a common slot index. -/
namespace Vector

variable {ι : Type} {Q : ι → Type}
abbrev Point (Q : ι → Type) := (i : ι) × Option (Q i)
abbrev Pred (Q : ι → Type) := Point Q → Prop

def Covers (S : Pred Q) := ∀ i, ∃ x, S ⟨i,x⟩

variable (op : ∀ i, Q i → Q i → Q i)

def combine (i : ι) : Option (Q i) → Option (Q i) → Option (Q i)
  | some q, some r => some (op i q r)
  | _, _ => none

def image (S T : Pred Q) (z : Point Q) : Prop :=
  ∃ (x y : Option (Q z.1)), S ⟨z.1,x⟩ ∧ T ⟨z.1,y⟩ ∧ z.2 = combine op z.1 x y

theorem covers {S T : Pred Q} (hs : Covers S) (ht : Covers T) :
    Covers (image op S T) := by
  intro i
  obtain ⟨x,hx⟩ := hs i
  obtain ⟨y,hy⟩ := ht i
  exact ⟨combine op i x y, x, y, hx, hy, rfl⟩

theorem poison {S T : Pred Q} (hs : Covers S) (ht : Covers T) (i : ι)
    (h : S ⟨i,none⟩ ∨ T ⟨i,none⟩) : image op S T ⟨i,none⟩ := by
  cases h with
  | inl h =>
    obtain ⟨y,hy⟩ := ht i
    exact ⟨none,y,h,hy,rfl⟩
  | inr h =>
    obtain ⟨x,hx⟩ := hs i
    exact ⟨x,none,hx,h,by cases x <;> rfl⟩

variable (start : ∀ i, Q i)
def run (i : ι) : Normalize.Code → Q i
  | .e => start i
  | .g l r => op i (run i l) (run i r)

def val : Normalize.Code → Pred Q
  | .e => fun z => z.2 = some (start z.1)
  | .g l r => image op (val l) (val r)

theorem exact_vector (t : Normalize.Code) (z : Point Q) :
    val op start t z ↔ z.2 = some (run op start z.1 t) := by
  induction t generalizing z with
  | e => rfl
  | g l r il ir =>
    obtain ⟨i,v⟩ := z
    constructor
    · rintro ⟨x,y,hx,hy,h⟩
      have ex : x = some (run op start i l) := (il _).mp hx
      have ey : y = some (run op start i r) := (ir _).mp hy
      subst x y
      exact h
    · intro h
      exact ⟨some (run op start i l), some (run op start i r),
        (il _).mpr rfl, (ir _).mpr rfl, h⟩

theorem accepted (F : ∀ i, Q i → Prop) (t : Normalize.Code) :
    (∀ z, val op start t z → ∃ q, z.2 = some q ∧ F z.1 q) ↔
    (∀ i, F i (run op start i t)) := by
  constructor
  · intro h i
    obtain ⟨q,eq,hq⟩ := h ⟨i,some (run op start i t)⟩
      ((exact_vector op start t _).mpr rfl)
    rw [Option.some.inj eq]
    exact hq
  · intro h z hz
    exact ⟨_,(exact_vector op start t z).mp hz,h _⟩
end Vector

/- The closure in Section 5.3, indexed by whole rounds. -/
namespace Supports
inductive Term where
  | leaf
  | unary : Term → Term
  | fork : Term → Term → Term
def height : Term → Nat
  | .leaf => 0
  | .unary t => height t + 1
  | .fork s t => max (height s) (height t) + 1

abbrev Pred (α : Type) := α → Prop
variable {α : Type} (f : α → α → α) (w : α → α)

def un (X : Pred α) (a : α) := ∃ x, X x ∧ w x = a
def bin (X Y : Pred α) (a : α) := ∃ x y, X x ∧ Y y ∧ f x y = a
def supp : Term → Pred α
  | .leaf => fun _ => True
  | .unary t => un w (supp t)
  | .fork s t => bin f (supp s) (supp t)

def round : Nat → Pred (Pred α)
  | 0 => fun X => X = (fun _ => True)
  | n+1 => fun X => round n X ∨
    (∃ Y, round n Y ∧ X = un w Y) ∨
    (∃ Y Z, round n Y ∧ round n Z ∧ X = bin f Y Z)

theorem saturation (n : Nat) (X : Pred α) :
    round f w n X ↔ ∃ t, height t ≤ n ∧ X = supp f w t := by
  induction n generalizing X with
  | zero =>
    constructor
    · intro h
      exact ⟨.leaf, Nat.le_refl _, h⟩
    · rintro ⟨t,h,rfl⟩
      cases t <;> simp_all [height, round, supp]
  | succ n ih =>
    rw [round]
    constructor
    · rintro (h | ⟨Y,hy,rfl⟩ | ⟨Y,Z,hy,hz,rfl⟩)
      · obtain ⟨t,ht,et⟩ := (ih _).mp h
        exact ⟨t, by omega, et⟩
      · obtain ⟨t,ht,rfl⟩ := (ih _).mp hy
        exact ⟨.unary t, Nat.succ_le_succ ht, rfl⟩
      · obtain ⟨s,hs,rfl⟩ := (ih _).mp hy
        obtain ⟨t,ht,rfl⟩ := (ih _).mp hz
        exact ⟨.fork s t, Nat.succ_le_succ (Nat.max_le.mpr ⟨hs,ht⟩), rfl⟩
    · rintro ⟨t,ht,rfl⟩
      cases t with
      | leaf => exact .inl ((ih _).mpr ⟨.leaf,Nat.zero_le _,rfl⟩)
      | unary t =>
        exact .inr (.inl ⟨_,(ih _).mpr ⟨t,Nat.le_of_succ_le_succ ht,rfl⟩,rfl⟩)
      | fork s t =>
        simp only [height, Nat.add_le_add_iff_right, Nat.max_le] at ht
        exact .inr (.inr ⟨_,_,(ih _).mpr ⟨s,ht.1,rfl⟩,(ih _).mpr ⟨t,ht.2,rfl⟩,rfl⟩)

/- For Section 6, the enumeration may have repetitions, so the bound also
   applies to a duplicate-free list of N states. -/
def sq : Nat → Pred α
  | 0 => fun _ => True
  | n+1 => bin f (sq n) (sq n)

def squareTree : Nat → Term
  | 0 => .leaf
  | n+1 => .fork (squareTree n) (squareTree n)

theorem square_support (n : Nat) : supp f w (squareTree n) = sq f n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [supp,squareTree,ih,sq]

theorem square_height (n : Nat) : height (squareTree n) = n := by
  induction n <;> simp_all [height,squareTree]

theorem descent (n : Nat) : ∀ a, sq f (n+1) a → sq f n a := by
  induction n with
  | zero => exact fun _ _ => trivial
  | succ n ih =>
    rintro _ ⟨x,y,hx,hy,rfl⟩
    exact ⟨x,y,ih x hx,ih y hy,rfl⟩

theorem inhabited_sq (a : α) (n : Nat) : ∃ x, sq f n x := by
  induction n with
  | zero => exact ⟨a,trivial⟩
  | succ n ih =>
    obtain ⟨x,hx⟩ := ih
    exact ⟨_,x,x,hx,hx,rfl⟩

theorem invariant (onto : ∀ a, ∃ x, w x = a)
    (compat : ∀ x y, w (f x y) = f (w x) (w y)) (n : Nat) :
    un w (sq f n) = sq f n := by
  induction n with
  | zero =>
    funext a
    apply propext
    obtain ⟨x,hx⟩ := onto a
    exact ⟨fun _ => trivial, fun _ => ⟨x,trivial,hx⟩⟩
  | succ n ih =>
    funext a
    apply propext
    constructor
    · rintro ⟨_,⟨x,y,hx,hy,rfl⟩,rfl⟩
      have xx : un w (sq f n) (w x) := ⟨x,hx,rfl⟩
      have yy : un w (sq f n) (w y) := ⟨y,hy,rfl⟩
      rw [ih] at xx yy
      exact ⟨_,_,xx,yy,(compat x y).symm⟩
    · rintro ⟨x,y,hx,hy,rfl⟩
      rw [← ih] at hx hy
      obtain ⟨i,hi,rfl⟩ := hx
      obtain ⟨j,hj,rfl⟩ := hy
      exact ⟨_,⟨i,j,hi,hj,rfl⟩,compat i j⟩

theorem contained (n : Nat) (stable : sq f (n+1) = sq f n)
    (inv : un w (sq f n) = sq f n) (t : Term) :
    ∀ x, sq f n x → supp f w t x := by
  induction t with
  | leaf => exact fun _ _ => trivial
  | unary t ih =>
    intro x hx
    rw [← inv] at hx
    obtain ⟨i,hi,rfl⟩ := hx
    exact ⟨i,ih i hi,rfl⟩
  | fork s t il ir =>
    intro x hx
    rw [← stable] at hx
    obtain ⟨i,j,hi,hj,rfl⟩ := hx
    exact ⟨i,j,il i hi,ir j hj,rfl⟩

open Classical in
noncomputable def count (X : Pred α) : List α → Nat
  | [] => 0
  | a :: l => (if X a then 1 else 0) + count X l

theorem count_mono {X Y : Pred α} (sub : ∀ x, X x → Y x) (l : List α) :
    count X l ≤ count Y l := by
  induction l with
  | nil => exact Nat.le_refl _
  | cons a l ih =>
    rw [count,count]
    have h := sub a
    split <;> split <;> first | omega | contradiction | grind

theorem count_strict {X Y : Pred α} (sub : ∀ x, X x → Y x)
    (l : List α) (z : α) (hz : z ∈ l) (hy : Y z) (hx : ¬ X z) :
    count X l < count Y l := by
  induction l with
  | nil => simp at hz
  | cons a l ih =>
    rw [count,count]
    cases List.mem_cons.mp hz with
    | inl h =>
      subst a
      rw [if_neg hx,if_pos hy]
      have hle := count_mono sub l
      omega
    | inr h =>
      have hlt := ih h
      have h := sub a
      split <;> split <;> first | omega | contradiction | grind

theorem stable_by (l : List α) (complete : ∀ x, x ∈ l) (a : α) :
    ∃ n, n < l.length ∧ sq f (n+1) = sq f n := by
  classical
  apply Classical.byContradiction
  intro h
  have drops : ∀ n, n < l.length → count (sq f (n+1)) l < count (sq f n) l := by
    intro n hn
    by_cases g : ∃ z, sq f n z ∧ ¬ sq f (n+1) z
    · obtain ⟨z,hy,hx⟩ := g
      exact count_strict (descent f n) l z (complete z) hy hx
    · apply False.elim
      apply h
      refine ⟨n, hn, ?_⟩
      funext x
      exact propext ⟨descent f n x,fun hx => Classical.byContradiction (fun h' => g ⟨x,hx,h'⟩)⟩
  have budget : ∀ n, n ≤ l.length → count (sq f n) l + n ≤ l.length := by
    intro n
    induction n with
    | zero =>
      intro _
      have aux : ∀ p : List α, count (sq f 0) p = p.length := by
        intro p
        induction p <;> simp_all only [count,sq,if_true,List.length_cons,List.length_nil,Nat.add_comm]
      simp [aux]
    | succ n ih =>
      intro hn
      have hlt := drops n hn
      have hle := ih (by omega)
      omega
  obtain ⟨z,hz⟩ := inhabited_sq f a l.length
  have hpos := count_strict (X := fun _ => False) (Y := sq f l.length)
    (fun _ h => False.elim h) l z (complete z) hz (by simp)
  have hle := budget l.length (Nat.le_refl _)
  omega

def Single (X : Pred α) := ∃ a, ∀ x, X x ↔ x = a

/-- A synchronizing term exists precisely when a perfect binary tree of
    height less than the length of any complete state listing synchronizes. -/
theorem boundary (onto : ∀ a, ∃ x, w x = a)
    (compat : ∀ x y, w (f x y) = f (w x) (w y))
    (l : List α) (complete : ∀ x, x ∈ l) :
    (∃ t, Single (supp f w t)) ↔
    (∃ n, height (squareTree n) < l.length ∧ Single (supp f w (squareTree n))) := by
  constructor
  · rintro ⟨t,a,ha⟩
    obtain ⟨n,hn,hs⟩ := stable_by f l complete a
    have hsub := contained f w n hs (invariant f w onto compat n) t
    obtain ⟨z,hz⟩ := inhabited_sq f a n
    have eq : z = a := (ha z).mp (hsub z hz)
    subst z
    refine ⟨n,by rw [square_height]; exact hn,?_⟩
    rw [square_support]
    refine ⟨a,fun x => ⟨fun hx => (ha x).mp (hsub x hx),?_⟩⟩
    rintro rfl
    exact hz
  · rintro ⟨n,_,h⟩
    exact ⟨squareTree n,h⟩
end Supports
end SyncDecision

namespace SyncDecision.Supports

/-- Enumerate subsets, represented as predicates, adding one state at a time. -/
def subsets {α : Type} : List α → List (Pred α)
  | [] => [fun _ => False]
  | a :: l => subsets l ++ (subsets l).map (fun P x => x = a ∨ P x)

variable {α : Type}
theorem subsets_size (l : List α) : (subsets l).length = 2 ^ l.length := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [subsets,ih,Nat.pow_succ,Nat.mul_two]

theorem subsets_cover (l : List α) (P : Pred α) :
    (fun x => x ∈ l ∧ P x) ∈ subsets l := by
  induction l with
  | nil =>
    have h : (fun x : α => x ∈ ([] : List α) ∧ P x) = (fun _ => False) := by
      funext x
      simp
    rw [h]
    exact List.mem_cons_self
  | cons a l ih =>
    rw [subsets,List.mem_append]
    by_cases ha : P a
    · right
      apply List.mem_map.mpr
      refine ⟨_,ih,?_⟩
      funext x
      simp only [List.mem_cons]
      apply propext
      constructor
      · rintro (rfl | ⟨h,hp⟩)
        · exact ⟨.inl rfl, ha⟩
        · exact ⟨.inr h,hp⟩
      · rintro ⟨h,hp⟩
        exact h.imp_right (fun g => ⟨g,hp⟩)
    · left
      have eq : (fun x => x ∈ a :: l ∧ P x) = (fun x => x ∈ l ∧ P x) := by
        funext x
        simp only [List.mem_cons]
        apply propext
        constructor
        · rintro ⟨rfl | h, hp⟩
          · contradiction
          · exact ⟨h,hp⟩
        · rintro ⟨h,hp⟩
          exact ⟨.inr h,hp⟩
      rw [eq]
      exact ih

variable (f : α → α → α) (w : α → α)

theorem sat_stable (l : List α) (complete : ∀ x, x ∈ l) :
    ∃ n, n < 2 ^ l.length ∧ round f w n = round f w (n+1) := by
  classical
  let pool := subsets l
  let cost := fun n => count (round f w n) pool
  have sz : pool.length = 2 ^ l.length := subsets_size _
  have all : ∀ P, P ∈ pool := by
    intro P
    have eq : (fun x => x ∈ l ∧ P x) = P := by funext x; simp [complete]
    exact eq ▸ subsets_cover l P
  have pos : 0 < cost 0 := by
    have h := count_strict (X := fun _ => False) (Y := round f w 0)
      (fun _ h => False.elim h) pool (fun _ => True) (all _) rfl (by simp)
    exact Nat.lt_of_le_of_lt (Nat.zero_le _) h
  apply Classical.byContradiction
  intro contra
  have rises : ∀ n, n < pool.length → cost n < cost (n+1) := by
    intro n hn
    have sub : ∀ X, round f w n X → round f w (n+1) X := by
      intro X h
      rw [round]
      exact Or.inl h
    by_cases hx : ∃ X, round f w (n+1) X ∧ ¬ round f w n X
    · obtain ⟨X,hx,hy⟩ := hx
      exact count_strict sub pool X (all X) hx hy
    · apply False.elim
      apply contra
      refine ⟨n,by omega,?_⟩
      funext X
      exact propext ⟨sub X, fun h => Classical.byContradiction (fun h' => hx ⟨X,h,h'⟩)⟩
  have low : ∀ i, i ≤ pool.length → i < cost i := by
    intro i
    induction i with
    | zero => exact fun _ => pos
    | succ i ih =>
      intro h
      have u := rises i h
      have v := ih (by omega)
      omega
  have bound : ∀ (P : Pred (Pred α)) (s : List (Pred α)), count P s ≤ s.length := by
    intro P s
    induction s with
    | nil => exact Nat.le_refl _
    | cons a l ih =>
      rw [count,List.length_cons]
      split <;> omega
  exact Nat.not_lt_of_ge (bound _ pool) (low pool.length (Nat.le_refl _))

/-- On an N-element listing, every realizable support has a witness below
    height 2^N.  The paper's nonempty-subset count saves one more entry. -/
theorem saturation_cutoff (l : List α) (complete : ∀ x, x ∈ l) (X : Pred α) :
    (∃ t, X = supp f w t) ↔
    (∃ t, height t < 2 ^ l.length ∧ X = supp f w t) := by
  constructor
  · obtain ⟨n,hn,stable⟩ := sat_stable f w l complete
    have closed : ∀ t, round f w n (supp f w t) := by
      intro t
      induction t with
      | leaf => exact (saturation f w n _).mpr ⟨.leaf,Nat.zero_le _,rfl⟩
      | unary t ih =>
        rw [stable,round]
        exact .inr (.inl ⟨_,ih,rfl⟩)
      | fork s t il ir =>
        rw [stable,round]
        exact .inr (.inr ⟨_,_,il,ir,rfl⟩)
    rintro ⟨t,rfl⟩
    obtain ⟨u,hu,he⟩ := (saturation f w n _).mp (closed t)
    exact ⟨u,Nat.lt_of_le_of_lt hu hn,he⟩
  · rintro ⟨t,_,he⟩
    exact ⟨t,he⟩
end SyncDecision.Supports
