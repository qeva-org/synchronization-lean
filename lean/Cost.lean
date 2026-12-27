import Std

/-!
The induction in Lemma 3.4, independently of the concrete table implementation.
0 codes minus infinity. A finite score j is stored as j+1. T = 2L+2
is the code for an empty fiber. u and v flag absence of p and q.
The relation Row lists one-directional consequences of the tagged blocks.
It allows nondeterministic scores and arbitrary dirty configurations.
-/
namespace Synchronization.Cost
set_option maxHeartbeats 1500000

structure P where
  d : Nat
  l : Nat
  r : Nat
  u : Nat
  v : Nat

def P.b (x : P) := min x.l x.r
def P.s (x : P) := min x.l (if x.r = 0 then 0 else x.r+1)
def P.flip (x : P) : P := {x with u := x.v, v := x.u}
def full : P := ⟨0,0,0,0,0⟩

structure Valid (T : Nat) (x : P) : Prop where
  d : x.d ≤ T
  l : x.l ≤ T
  r : x.r ≤ T
  anc : x.u + x.v ≤ 1

/-- One orientation of the local rules. Both orientations are required.
copyL/R follow from anti-monotonicity. rr and poisonR use coverage.
reset uses the goal transversal. mix uses rigidity and the score-step inequality. -/
structure Row (T : Nat) (x y z : P) : Prop where
  copyL : y.u = 0 → z.l ≤ x.d
  copyR : y.v = 0 → z.r ≤ x.d
  missing : x.l = T → x.r = T → z.d = T
  rr : x.r < T → y.r < T → z.d = 0
  poisonR : x.r = 0 → y.b < T → z.d = 0
  reset : 1 < z.d → x.l < T → y.l < T → T-1 ≤ x.l
  mix : 1 < z.d → x.r < T → y.l < T →
    3 ≤ z.d ∧ z.d < T ∧ z.d ≤ x.r+2 ∧ z.d ≤ y.l+2

/-- Any finite tree with consistent local score data, height and expanded leaves. -/
inductive Run (T : Nat) : P → Nat → Nat → Prop
  | leaf : Run T full 0 1
  | unary {x h k} : Run T x h k → Run T x.flip (h+1) k
  | binary {x y z h i k m} : Run T x h k → Run T y i m →
    Valid T z → z.u = 0 → Row T x y z → Row T y x z →
    Run T z (max h i+1) (k+m)

def W (T a : Nat) := if a = 0 then 0 else 2^(if T ≤ a then a else a-1)

structure Bound (T : Nat) (x : P) (h k : Nat) : Prop where
  mid : 0 < x.d → x.u + 2 + x.d ≤ h
  side : 0 < x.s → x.u + 3 + x.s ≤ h
  joint : 0 < x.d → 0 < x.s → x.u + 2 + x.d + x.s ≤ h
  km : 8 * W T x.d ≤ k
  ks : 16 * W T x.b ≤ k

variable {T h i k m : Nat} {x y z : P}

theorem Run.valid (r : Run T x h k) : Valid T x := by
  induction r with
  | leaf => constructor <;> simp [full]
  | unary _ ih => rcases ih with ⟨a,b,c,d⟩; constructor <;> simp [P.flip] <;> omega
  | binary _ _ ok _ _ _ _ _ => exact ok

theorem mono {a b : Nat} (ab : a ≤ b) : W T a ≤ W T b := by
  unfold W
  by_cases ha : a = 0
  · simp [ha]
  have hb : b ≠ 0 := by omega
  rw [if_neg ha, if_neg hb]
  apply Nat.pow_le_pow_right (by decide)
  split <;> split <;> omega

theorem jump (ht : 3 ≤ T) : W T T = 4 * W T (T-1) := by
  have e : T = T-1-1+2 := by omega
  simp only [W, if_neg (show T ≠ 0 by omega), if_neg (show T-1 ≠ 0 by omega),
    if_pos (Nat.le_refl T), if_neg (show ¬ T ≤ T-1 by omega)]
  calc
    2^T = 2^(T-1-1+2) := congrArg (fun n : Nat => 2^n) e
    _ = _ := by rw [Nat.pow_add, Nat.mul_comm]

theorem two {a : Nat} (lo : 3 ≤ a) (hi : a < T) :
    W T a = 4 * W T (a-2) := by
  simp only [W, if_neg (show a ≠ 0 by omega), if_neg (show a-2 ≠ 0 by omega),
    if_neg (show ¬ T ≤ a by omega), if_neg (show ¬ T ≤ a-2 by omega)]
  have e : a-1 = a-2-1+2 := by omega
  rw [e, Nat.pow_add, Nat.mul_comm]

structure Small (x : P) (h k : Nat) : Prop where
  pos : 0 < k
  first : k = 1 → x = full
  tiny : h < 2 → k ≤ 2
  mid : k ≤ 2 → x.d = 0
  right : k ≤ 3 → x.r = 0

theorem small (ht : 3 ≤ T) (r : Run T x h k) : Small x h k := by
  induction r with
  | leaf => constructor <;> simp [full]
  | unary _ a =>
    refine ⟨a.pos, fun hk => ?_, fun hh => a.tiny (by omega), a.mid, a.right⟩
    rw [a.first hk]; rfl
  | @binary x y z h i k m rx ry _ _ xy yx a b =>
    have ak := a.pos
    have bm := b.pos
    have leafA : h = 0 → k = 1 := by
      intro hh
      cases rx <;> omega
    have leafB : i = 0 → m = 1 := by
      intro hh
      cases ry <;> omega
    refine ⟨by omega, by intro; omega, by intro; omega, ?_, ?_⟩
    · intro hk
      apply xy.rr
      · rw [a.first (by omega)]; simp [full]; omega
      · rw [b.first (by omega)]; simp [full]; omega
    · intro hk
      by_cases e : m = 1
      · have ci := xy.copyR (by rw [b.first e]; rfl)
        have := a.mid (by omega)
        omega
      · have ci := yx.copyR (by rw [a.first (by omega)]; rfl)
        have := b.mid (by omega)
        omega

theorem sideCopy (vy : Valid T y) (r : Row T x y z) :
    z.b ≤ x.d ∧ z.s ≤ x.d + y.u := by
  have := vy.anc
  have l := r.copyL
  have a := r.copyR
  unfold P.b P.s
  split <;> omega

theorem cleanCopy (vy : Valid T y) (r : Row T x y z) (hs : 0 < z.s) : 0 < x.d := by
  have := vy.anc
  have l := r.copyL
  have a := r.copyR
  unfold P.s at hs
  split at hs <;> omega

/-- Separate the middle and joint obligations from the side bounds. -/
structure Core (T : Nat) (z : P) (H K : Nat) : Prop where
  mid : 0 < z.d → 2 + z.d ≤ H
  joint : 0 < z.d → 0 < z.s → 2 + z.d + z.s ≤ H
  km : 8 * W T z.d ≤ K

theorem emptyChild (vx : Valid T x) (vy : Valid T y)
    (xy : Row T x y z) (a : Bound T x h k) (e : x.b = T) (ht : 3 ≤ T) :
    Core T z (max h i+1) (k+m) := by
  have el := vx.l
  have er := vx.r
  unfold P.b at e
  have d := xy.missing (by omega) (by omega)
  have s : x.s = T := by unfold P.s; split <;> omega
  have hs := a.side (by omega)
  have sc := (sideCopy vy xy).2
  have := vy.anc
  refine ⟨by omega, ?_, ?_⟩
  · intro _ sz
    have hj := a.joint (cleanCopy vy xy sz) (by omega)
    omega
  · have hk := a.ks
    rw [show x.b = T from e] at hk
    rw [d]
    omega

theorem mixStep (ht : 3 ≤ T) (vx : Valid T x) (vy : Valid T y)
    (xy : Row T x y z) (yx : Row T y x z)
    (a : Bound T x h k) (b : Bound T y i m)
    (hd : 1 < z.d) (xr : x.r < T) (yl : y.l < T) (yr : y.r = T) :
    Core T z (max h i+1) (k+m) := by
  obtain ⟨lo,hi,r,l⟩ := xy.mix hd xr yl
  have xl : T-1 ≤ x.l := by
    by_cases E : x.l < T
    · exact xy.reset hd E yl
    · omega
  have sb : z.d-2 ≤ x.b := by unfold P.b; omega
  have tb : z.d-2 ≤ y.b := by unfold P.b; omega
  have ss : z.d-1 ≤ x.s := by unfold P.s; split <;> omega
  have ts : z.d-2 ≤ y.s := by unfold P.s; split <;> omega
  have sx := (sideCopy vy xy).2
  have sy := (sideCopy vx yx).2
  have A := vx.anc
  have B := vy.anc
  refine ⟨?_, ?_, ?_⟩
  · intro _
    have := a.side (by omega)
    omega
  · intro _ sz
    have c1 := cleanCopy vy xy sz
    have c2 := cleanCopy vx yx sz
    by_cases E : y.u ≤ x.u
    · have := a.joint (by omega) (by omega)
      omega
    · have := b.joint (by omega) (by omega)
      omega
  · have A1 := a.ks
    have B1 := b.ks
    have A2 := mono (T:=T) sb
    have B2 := mono (T:=T) tb
    rw [two lo hi]
    omega

theorem core (ht : 3 ≤ T) (rx : Run T x h k) (ry : Run T y i m)
    (vz : Valid T z) (xy : Row T x y z) (yx : Row T y x z)
    (a : Bound T x h k) (b : Bound T y i m)
    (side : 0 < z.s → 3 + z.s ≤ max h i+1) :
    Core T z (max h i+1) (k+m) := by
  have vx := rx.valid
  have vy := ry.valid
  by_cases dirty : z.d = 0
  · constructor <;> simp [dirty, W]
  have hx : x.b ≤ T := Nat.le_trans (Nat.min_le_left ..) vx.l
  have hy : y.b ≤ T := Nat.le_trans (Nat.min_le_left ..) vy.l
  by_cases ex : x.b = T
  · exact emptyChild vx vy xy a ex ht
  by_cases ey : y.b = T
  · rw [Nat.max_comm, Nat.add_comm k m]
    exact emptyChild vy vx yx b ey ht
  by_cases seed : z.d = 1
  · have sa := small ht rx
    have sb := small ht ry
    have ka : 3 < k := by
      apply Classical.byContradiction; intro e
      exact dirty (xy.poisonR (sa.right (by omega)) (by omega))
    have kb : 3 < m := by
      apply Classical.byContradiction; intro e
      exact dirty (yx.poisonR (sb.right (by omega)) (by omega))
    have ha := sa.tiny
    have w : W T z.d = 1 := by simp [seed, W, show ¬T ≤ 1 by omega]
    exact ⟨by omega, by intro _ hs; specialize side hs; omega, by omega⟩
  have hd : 1 < z.d := by omega
  have right := xy.rr
  have A := vx.r
  have B := vy.r
  by_cases xr : x.r < T
  · have yl : y.l < T := by unfold P.b at hy ey; omega
    exact mixStep ht vx vy xy yx a b hd xr yl (by omega)
  by_cases yr : y.r < T
  · have xl : x.l < T := by unfold P.b at hx ex; omega
    rw [Nat.max_comm, Nat.add_comm k m]
    exact mixStep ht vy vx yx xy b a hd yr xl (by omega)
  have xl : x.l < T := by unfold P.b at hx ex; omega
  have yl : y.l < T := by unfold P.b at hy ey; omega
  have ll := xy.reset hd xl yl
  have lr := yx.reset hd yl xl
  have ss : x.s = T-1 := by unfold P.s; split <;> omega
  have ts : y.s = T-1 := by unfold P.s; split <;> omega
  have sx := (sideCopy vy xy).2
  have sy := (sideCopy vx yx).2
  have au := vx.anc
  have bu := vy.anc
  have dt := vz.d
  refine ⟨?_, ?_, ?_⟩
  · have := a.side (by omega)
    omega
  · intro _ sz
    have c1 := cleanCopy vy xy sz
    have c2 := cleanCopy vx yx sz
    by_cases flags : y.u ≤ x.u
    · have := a.joint (by omega) (by omega)
      omega
    · have := b.joint (by omega) (by omega)
      omega
  · have A1 := a.ks
    have B1 := b.ks
    have A2 : x.b = T-1 := by unfold P.b; omega
    have B2 : y.b = T-1 := by unfold P.b; omega
    rw [A2] at A1
    rw [B2] at B1
    have cmp := mono (T:=T) dt
    rw [jump ht] at cmp
    omega

theorem simultaneous (ht : 3 ≤ T) (r : Run T x h k) : Bound T x h k := by
  induction r with
  | leaf => constructor <;> simp [full,P.s,P.b,W]
  | @unary x h k rx a =>
    have := rx.valid.anc
    exact ⟨fun d => by have := a.mid d; simp [P.flip]; omega,
           fun s => by have := a.side s; change x.v + 3 + x.s ≤ h+1; omega,
           fun d s => by have := a.joint d s; change x.v + 2 + x.d + x.s ≤ h+1; omega,
           a.km,a.ks⟩
  | @binary x y z h i k m rx ry vz flag xy yx a b =>
    obtain ⟨xb,xs⟩ := sideCopy ry.valid xy
    obtain ⟨yb,ys⟩ := sideCopy rx.valid yx
    have side : 0 < z.s → 3 + z.s ≤ max h i+1 := by
      intro hs
      have aa := a.mid (cleanCopy ry.valid xy hs)
      have bb := b.mid (cleanCopy rx.valid yx hs)
      omega
    have c := core ht rx ry vz xy yx a b side
    refine ⟨by rw [flag]; exact c.mid, by rw [flag]; exact side, by rw [flag]; exact c.joint, c.km, ?_⟩
    have ha := a.km
    have hb := b.km
    have ma := mono (T:=T) xb
    have mb := mono (T:=T) yb
    omega

theorem singleton {L : Nat} (pos : 0 < L) (r : Run (2*L+2) x h k)
    (d : x.d = 2*L+2) (l : x.l = 2*L+2) (u : x.r = 2*L+2) :
    4*L+6 ≤ h ∧ 2^(2*L+6) ≤ k := by
  have a := simultaneous (by omega) r
  have s : x.s = 2*L+2 := by simp [P.s,l,u]
  have b : x.b = 2*L+2 := by simp [P.b,l,u]
  have j := a.joint (by omega) (by omega)
  have c := a.ks
  rw [b,show W (2*L+2) (2*L+2) = 2^(2*L+2) by simp [W]] at c
  rw [show 2*L+6 = (2*L+2)+4 by omega, Nat.pow_add]
  simp only [show (2:Nat)^4 = 16 by decide]; omega

#print axioms simultaneous
#print axioms singleton
end Synchronization.Cost
