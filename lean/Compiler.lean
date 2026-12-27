import Std

/-!
The two directions of the three-tag compiler at the fiber equations.
The source hypotheses are fields. Empty target data means no tag is present.
The final section verifies these equations directly against the point table.
-/
namespace SyncCompiler

abbrev Sub (B : Type) := B → Prop
def Inc {B : Type} (X Y : Sub B) := ∀ ⦃x⦄, X x → Y x
def Has {B : Type} (X : Sub B) := ∃ x, X x

structure Source where
  B : Type
  I : Type
  first : I
  slot : B → I
  c : I → B
  poison : I → B
  sc : ∀ i, slot (c i) = i
  sp : ∀ i, slot (poison i) = i
  good : Sub B
  bad : ∀ i, ¬ good (poison i)
  meet : I → I → I
  idem : ∀ i, meet i i = i
  ν : B → B → Option B

namespace Source
variable (a : Source)
def C : Sub a.B := fun z => ∃ i, z = a.c i
def P : Sub a.B := fun z => ∃ i, z = a.poison i
def Cover (X : Sub a.B) := ∀ i, ∃ x, X x ∧ a.slot x = i
def Clean (X : Sub a.B) := ∀ i, ¬ X (a.poison i)
def image (X Y : Sub a.B) : Sub a.B :=
  fun z => ∃ x y, X x ∧ Y y ∧ a.ν x y = some z

structure Laws : Prop where
  cover : ∀ {X Y}, a.Cover X → a.Cover Y → a.Cover (a.image X Y)
  persist : ∀ {X Y}, a.Cover X → a.Cover Y →
    ∀ i, X (a.poison i) ∨ Y (a.poison i) → a.image X Y (a.poison i)

-- The three non-anchor alternatives in beta, before taking an image.
def Out (x y z : a.B) : Prop :=
  (a.good x ∧ ¬ a.good y ∧ z = a.c (a.slot x)) ∨
  (¬ a.good x ∧ a.good y ∧ z = a.c (a.slot y)) ∨
  (¬ a.good x ∧ ¬ a.good y ∧ z = a.c (a.meet (a.slot x) (a.slot y)))

def reset (X Y : Sub a.B) : Sub a.B :=
  fun z => ∃ x y, X x ∧ Y y ∧ a.Out x y z

def rr (X Y : Sub a.B) : Sub a.B :=
  fun z => ∃ i, z = a.poison i ∧ (∃ x, X x ∧ a.slot x = i) ∧
    (∃ y, Y y ∧ a.slot y = i)

theorem reset_upper {X Y} : Inc (a.reset X Y) a.C := by
  rintro z ⟨x,y,_,_,(⟨_,_,h⟩|⟨_,_,h⟩|⟨_,_,h⟩)⟩
  all_goals exact ⟨_, h⟩

theorem reset_bad {X Y} (cx : a.Cover X) (cy : a.Cover Y)
    (h : ¬(Inc X a.good ∧ Inc Y a.good)) : Inc a.C (a.reset X Y) := by
  rintro z ⟨i,rfl⟩
  obtain ⟨x,hx,sx⟩ := cx i
  obtain ⟨y,hy,sy⟩ := cy i
  by_cases gx : a.good x
  · by_cases gy : a.good y
    · by_cases allx : Inc X a.good
      · have : ∃ t, Y t ∧ ¬ a.good t := by
          apply Classical.byContradiction; intro no
          exact h ⟨allx, fun t ht => Classical.byContradiction fun nt => no ⟨t,ht,nt⟩⟩
        obtain ⟨t,ht,nt⟩ := this
        exact ⟨x,t,hx,ht,.inl ⟨gx,nt,by rw [sx]⟩⟩
      · have : ∃ t, X t ∧ ¬ a.good t := by
          apply Classical.byContradiction; intro no
          exact allx fun t ht => Classical.byContradiction fun nt => no ⟨t,ht,nt⟩
        obtain ⟨t,ht,nt⟩ := this
        exact ⟨t,y,ht,hy,.inr (.inl ⟨nt,gy,by rw [sy]⟩)⟩
    · exact ⟨x,y,hx,hy,.inl ⟨gx,gy,by rw [sx]⟩⟩
  · by_cases gy : a.good y
    · exact ⟨x,y,hx,hy,.inr (.inl ⟨gx,gy,by rw [sy]⟩)⟩
    · exact ⟨x,y,hx,hy,.inr (.inr ⟨gx,gy,by rw [sx,sy,a.idem]⟩)⟩

theorem reset_good {X Y} (h : Inc X a.good ∧ Inc Y a.good) :
    ¬ Has (a.reset X Y) := by
  rintro ⟨z,x,y,hx,hy,(⟨_,n,_⟩|⟨n,_,_⟩|⟨n,_,_⟩)⟩
  · exact n (h.2 hy)
  · exact n (h.1 hx)
  · exact n (h.1 hx)

inductive Tree
  | e
  | g (s t : Tree)

inductive Term
  | x
  | w (s : Term)
  | f (s t : Term)

def value : Tree → Sub a.B
  | .e => a.C
  | .g s t => a.image (value s) (value t)

def Tree.h : Tree → Nat
  | .e => 0
  | .g s t => 1 + max s.h t.h

def Tree.k : Tree → Nat
  | .e => 1
  | .g s t => s.k + t.k

def Term.h : Term → Nat
  | .x => 0
  | .w s => 1 + s.h
  | .f s t => 1 + max s.h t.h

def Term.k : Term → Nat
  | .x => 1
  | .w s => s.k
  | .f s t => s.k + t.k

theorem Term.pos (s : Term) : 1 ≤ s.k := by
  induction s <;> simp only [Term.k] <;> omega

structure Fib where
  p : Prop
  q : Prop
  D : Sub a.B
  L : Sub a.B
  R : Sub a.B

def mul (S T : a.Fib) : a.Fib where
  p := True
  q := False
  D z := a.reset S.L T.L z ∨ a.image S.L T.R z ∨ a.image T.L S.R z ∨ a.rr S.R T.R z
  L z := (T.p ∧ S.D z) ∨ (S.p ∧ T.D z)
  R z := (T.q ∧ S.D z) ∨ (S.q ∧ T.D z)

def flip (S : a.Fib) : a.Fib := ⟨S.q,S.p,S.D,S.L,S.R⟩

def support : Term → a.Fib
  | .x => ⟨True, True, fun _ => True, fun _ => True, fun _ => True⟩
  | .w s => a.flip (support s)
  | .f s t => a.mul (support s) (support t)

def Cert (X : Sub a.B) (h k : Nat) :=
  ∃ u : Tree, Inc (a.value u) X ∧ u.h ≤ h ∧ u.k ≤ k

def Safe (X : Sub a.B) (h k : Nat) :=
  Has X → a.Cover X ∧ (a.Clean X → a.Cert X h k)

structure Invariant (S : a.Fib) (h k : Nat) : Prop where
  anchor : S.p ∨ S.q
  D : a.Safe S.D h k
  L : a.Safe S.L h k
  R : a.Safe S.R h k

theorem weaken {X Y h k m n} (s : a.Safe X h k) (ex : Has X)
    (sub : Inc X Y) (hh : h ≤ m) (kk : k ≤ n) :
    a.Cover Y ∧ (a.Clean Y → a.Cert Y m n) := by
  obtain ⟨cov,det⟩ := s ex
  constructor
  · intro i
    obtain ⟨x,hx,xi⟩ := cov i
    exact ⟨x,sub hx,xi⟩
  · intro clean
    obtain ⟨u,inc,uh,uk⟩ := det (fun i hx => clean i (sub hx))
    exact ⟨u,fun _ hu => sub (inc hu), Nat.le_trans uh hh, Nat.le_trans uk kk⟩

theorem mixed (laws : a.Laws) {X Y h k m n}
    (s : a.Safe X h k) (t : a.Safe Y m n) :
    a.Safe (a.image X Y) (1 + max h m) (k+n) := by
  rintro ⟨_,x,y,hx,hy,_⟩
  obtain ⟨cx,dx⟩ := s ⟨x,hx⟩
  obtain ⟨cy,dy⟩ := t ⟨y,hy⟩
  refine ⟨laws.cover cx cy, fun cl => ?_⟩
  obtain ⟨u,cu,hu,ku⟩ := dx fun i hi => cl i (laws.persist cx cy i (.inl hi))
  obtain ⟨v,cv,hv,kv⟩ := dy fun i hi => cl i (laws.persist cx cy i (.inr hi))
  refine ⟨.g u v, ?_, ?_, ?_⟩
  · rintro z ⟨b,c,hb,hc,hz⟩
    exact ⟨b,c,cu hb,cv hc,hz⟩
  · simp only [Tree.h]; omega
  · simp only [Tree.k]; omega

theorem fromReset {X Y h k m n} (s : a.Safe X h k) (t : a.Safe Y m n)
    {i j : Nat} (hj : 1 ≤ j) : a.Safe (a.reset X Y) i j := by
  intro ex
  obtain ⟨z,x,y,hx,hy,ho⟩ := ex
  have sub := a.reset_bad (s ⟨x,hx⟩).1 (t ⟨y,hy⟩).1
    (fun h => a.reset_good h ⟨z,x,y,hx,hy,ho⟩)
  exact ⟨fun l => ⟨_,sub ⟨l,rfl⟩,a.sc l⟩, fun _ => ⟨.e,sub,Nat.zero_le _,hj⟩⟩

theorem fromRR {X Y h k m n} (s : a.Safe X h k) (t : a.Safe Y m n)
    {i j : Nat} : a.Safe (a.rr X Y) i j := by
  rintro ⟨_,l,rfl,⟨x,hx,_⟩,⟨y,hy,_⟩⟩
  have allp : ∀ r, a.rr X Y (a.poison r) :=
    fun r => ⟨r,rfl,(s ⟨x,hx⟩).1 r,(t ⟨y,hy⟩).1 r⟩
  exact ⟨fun r => ⟨_,allp r,a.sp r⟩, fun c => False.elim (c l (allp l))⟩

theorem unionSafe {X Y h k} (s : a.Safe X h k) (t : a.Safe Y h k) :
    a.Safe (fun x => X x ∨ Y x) h k := by
  rintro ⟨z,hz|hz⟩
  · exact a.weaken s ⟨z,hz⟩ (fun _ hx => .inl hx) (Nat.le_refl _) (Nat.le_refl _)
  · exact a.weaken t ⟨z,hz⟩ (fun _ hx => .inr hx) (Nat.le_refl _) (Nat.le_refl _)

theorem copySafe {X h k m n} (s : a.Safe X h k) (p : Prop)
    (hh : h ≤ m) (kk : k ≤ n) : a.Safe (fun x => p ∧ X x) m n := by
  rintro ⟨z,hp,hz⟩
  exact a.weaken s ⟨z,hz⟩ (fun _ hx => ⟨hp,hx⟩) hh kk

theorem decode (laws : a.Laws) (u : Term) :
    a.Invariant (a.support u) u.h u.k := by
  induction u with
  | x =>
    have leaf : a.Safe (fun _ => True) 0 1 :=
      fun _ => ⟨fun i => ⟨_,trivial,a.sc i⟩,
        fun c => False.elim (c a.first trivial)⟩
    exact ⟨.inl trivial,leaf,leaf,leaf⟩
  | w u ih =>
    have lift {X} (s : a.Safe X u.h u.k) : a.Safe X (1 + u.h) u.k :=
      fun ex => a.weaken s ex (fun _ hx => hx) (by omega) (Nat.le_refl _)
    exact ⟨ih.anchor.symm,lift ih.D,lift ih.L,lift ih.R⟩
  | f u v l r =>
    simp only [support, Term.h, Term.k]
    constructor
    · exact .inl trivial
    · have rev := a.mixed laws r.L l.R
      rw [Nat.max_comm, Nat.add_comm v.k] at rev
      exact a.unionSafe (a.fromReset l.L r.L (by have := u.pos; omega))
        (a.unionSafe (a.mixed laws l.L r.R) (a.unionSafe rev (a.fromRR l.R r.R)))
    · exact a.unionSafe (a.copySafe (m := 1 + max u.h v.h) (n := u.k+v.k) l.D _ (by omega) (by omega))
        (a.copySafe (m := 1 + max u.h v.h) (n := u.k+v.k) r.D _ (by omega) (by omega))
    · exact a.unionSafe (a.copySafe (m := 1 + max u.h v.h) (n := u.k+v.k) l.D _ (by omega) (by omega))
        (a.copySafe (m := 1 + max u.h v.h) (n := u.k+v.k) r.D _ (by omega) (by omega))

def Data (S : a.Fib) := Has S.D ∨ Has S.L ∨ Has S.R

theorem noMiddle {S T} (nt : ¬ a.Data (a.mul S T)) (anc : T.p ∨ T.q) :
    ¬ Has S.D := by
  rintro ⟨x,hx⟩
  rcases anc with p|q
  · exact nt (.inr (.inl ⟨x,.inl ⟨p,hx⟩⟩))
  · exact nt (.inr (.inr ⟨x,.inl ⟨q,hx⟩⟩))

theorem bothGood (laws : a.Laws) {S T h k m n}
    (s : a.Invariant S h k) (t : a.Invariant T m n)
    (sd : a.Data S) (td : a.Data T) (nt : ¬ a.Data (a.mul S T)) :
    (Has S.L ∧ Inc S.L a.good) ∧ (Has T.L ∧ Inc T.L a.good) := by
  have sside := sd.resolve_left (a.noMiddle nt t.anchor)
  have tside : Has T.L ∨ Has T.R := by
    apply td.resolve_left
    rintro ⟨x,hx⟩
    rcases s.anchor with p|q
    · exact nt (.inr (.inl ⟨x,.inr ⟨p,hx⟩⟩))
    · exact nt (.inr (.inr ⟨x,.inr ⟨q,hx⟩⟩))
  rcases sside with sl|sr <;> rcases tside with tl|tr
  · have incl : Inc S.L a.good ∧ Inc T.L a.good := by
      apply Classical.byContradiction; intro bad
      have sub := a.reset_bad (s.L sl).1 (t.L tl).1 bad
      exact nt (.inl ⟨_,.inl (sub ⟨a.first,rfl⟩)⟩)
    exact ⟨⟨sl,incl.1⟩,⟨tl,incl.2⟩⟩
  · obtain ⟨z,hz,_⟩ := laws.cover (s.L sl).1 (t.R tr).1 a.first
    exact False.elim (nt (.inl ⟨z,.inr (.inl hz)⟩))
  · obtain ⟨z,hz,_⟩ := laws.cover (t.L tl).1 (s.R sr).1 a.first
    exact False.elim (nt (.inl ⟨z,.inr (.inr (.inl hz))⟩))
  · have rr : a.rr S.R T.R (a.poison a.first) :=
      ⟨_,rfl,(s.R sr).1 a.first,(t.R tr).1 a.first⟩
    exact False.elim (nt (.inl ⟨_,.inr (.inr (.inr rr))⟩))

-- One pair extracted at a deepest synchronizing subtree.
def Pair (h k : Nat) := ∃ x y : Tree, Inc (a.value x) a.good ∧
  Inc (a.value y) a.good ∧ 1 + max x.h y.h ≤ h ∧ x.k + y.k ≤ k

theorem transfer (laws : a.Laws) (u : Term) (sync : ¬ a.Data (a.support u)) :
    a.Pair u.h u.k := by
  induction u with
  | x => exact False.elim (sync (.inl ⟨a.c a.first,trivial⟩))
  | w u ih =>
    obtain ⟨x,y,hx,hy,hh,hk⟩ := ih sync
    exact ⟨x,y,hx,hy,by simp only [Term.h]; omega,hk⟩
  | f u v l r =>
    simp only [Term.h,Term.k]
    by_cases su : a.Data (a.support u)
    · by_cases sv : a.Data (a.support v)
      · have iu := a.decode laws u
        have iv := a.decode laws v
        obtain ⟨⟨sl,sg⟩,⟨tl,tg⟩⟩ := a.bothGood laws iu iv su sv sync
        obtain ⟨x,hx,ux,kx⟩ := (iu.L sl).2 fun i hi => a.bad i (sg hi)
        obtain ⟨y,hy,vy,ky⟩ := (iv.L tl).2 fun i hi => a.bad i (tg hi)
        exact ⟨x,y,fun _ hz => sg (hx hz),fun _ hz => tg (hy hz),by omega,by omega⟩
      · obtain ⟨x,y,hx,hy,hh,hk⟩ := r sv
        exact ⟨x,y,hx,hy,by omega,by omega⟩
    · obtain ⟨x,y,hx,hy,hh,hk⟩ := l su
      exact ⟨x,y,hx,hy,by omega,by omega⟩

theorem lower (laws : a.Laws) (u : Term) (sync : ¬ a.Data (a.support u))
    (h k : Nat) (bound : ∀ t, Inc (a.value t) a.good → h ≤ t.h ∧ k ≤ t.k) :
    h+1 ≤ u.h ∧ 2*k ≤ u.k := by
  obtain ⟨x,y,hx,hy,hh,hk⟩ := a.transfer laws u sync
  have := bound x hx
  have := bound y hy
  omega


-- Forward construction. Reachability has no primitive selected-input operation.
def zero : Sub a.B := fun _ => False
def whole : Sub a.B := fun _ => True
def rep (D L R : Sub a.B) : a.Fib := ⟨True,False,D,L,R⟩
def Reach (S : a.Fib) := ∃ t, a.support t = S

theorem pairReaches {S T} (l : a.Reach S) (r : a.Reach T) : a.Reach (a.mul S T) := by
  obtain ⟨u,rfl⟩ := l
  obtain ⟨v,rfl⟩ := r
  exact ⟨.f u v,rfl⟩

theorem flipReaches {S} (l : a.Reach S) : a.Reach (a.flip S) := by
  obtain ⟨u,rfl⟩ := l
  exact ⟨.w u,rfl⟩

theorem noImageLeft (X) : a.image a.zero X = a.zero := by
  funext z; simp [image,zero]

theorem noImageRight (X) : a.image X a.zero = a.zero := by
  funext z; simp [image,zero]

theorem noResetRight (X) : a.reset X a.zero = a.zero := by
  funext z; simp [reset,zero]

theorem noRRLeft (X) : a.rr a.zero X = a.zero := by
  funext z; simp [rr,zero]

theorem square {D L} (h : a.Reach (a.rep D L a.zero)) :
    a.Reach (a.rep (a.reset L L) D a.zero) ∧
    a.Reach (a.rep (a.reset L L) a.zero D) := by
  have l := a.pairReaches h h
  have t := a.flipReaches h
  have r := a.pairReaches t t
  simp only [flip,mul,rep,noImageRight,noRRLeft] at l r
  simp [zero] at l r
  exact ⟨l,r⟩

theorem cross {D L R} (l : a.Reach (a.rep D L a.zero)) (r : a.Reach (a.rep D a.zero R)) :
    a.Reach (a.rep (a.image L R) D a.zero) := by
  have e := a.pairReaches l r
  simp only [mul,rep,noImageLeft,noResetRight,noRRLeft] at e
  simp [zero] at e
  exact e

theorem resetC {X} (cx : a.Cover X) (nx : ¬ Inc X a.good) :
    a.reset X X = a.C := by
  funext z
  exact propext ⟨fun h => a.reset_upper h,
    fun h => a.reset_bad cx cx (fun g => nx g.1) h⟩

theorem resetZero {X} (hx : Inc X a.good) : a.reset X X = a.zero := by
  funext z
  exact propext ⟨fun h => a.reset_good ⟨hx,hx⟩ ⟨z,h⟩,fun h => False.elim h⟩

def U : Sub a.B := fun z => a.reset a.whole a.whole z ∨
    a.image a.whole a.whole z ∨ a.image a.whole a.whole z ∨ a.rr a.whole a.whole z

theorem initialSupports :
    a.Reach (a.rep a.C a.C a.zero) ∧ a.Reach (a.rep a.C a.zero a.C) := by
  have hp : ∀ i, a.U (a.poison i) :=
    fun i => .inr (.inr (.inr ⟨i,rfl,⟨_,trivial,a.sp i⟩,⟨_,trivial,a.sp i⟩⟩))
  have ru : a.reset a.U a.U = a.C :=
    a.resetC (fun i => ⟨_,hp i,a.sp i⟩) (fun inc => a.bad a.first (inc (hp a.first)))
  have one : a.Reach (a.rep a.U a.whole a.whole) := by
    refine ⟨.f .x .x, ?_⟩
    unfold U whole; simp [support,mul,rep]
  have two : a.Reach (a.rep a.U a.U a.zero) := by
    have e := a.pairReaches one one
    unfold U at e ⊢; simp [rep,mul] at e ⊢
    exact e
  have three := (a.square two).1
  rw [ru] at three
  have four := a.square three
  rw [ru] at four
  exact four

theorem mixedSimulation (badC : ¬Inc a.C a.good) (t : Tree) :
    a.Reach (a.rep a.C (a.value t) a.zero) ∧
    a.Reach (a.rep a.C a.zero (a.value t)) := by
  induction t with
  | e => exact a.initialSupports
  | g s t l r =>
    have next := a.square (a.cross l.1 r.2)
    rw [a.resetC (fun i => ⟨_,⟨i,rfl⟩,a.sc i⟩ : a.Cover a.C) badC] at next
    exact next

theorem pureSimulation (seed : a.Reach (a.rep a.C a.zero a.zero)) (t : Tree) :
    a.Reach (a.rep (a.value t) a.zero a.zero) := by
  induction t with
  | e => exact seed
  | g s t l r =>
    have L := (a.square l).1
    have R := (a.square r).2
    rw [a.noResetRight] at L R
    exact a.cross L R

theorem forward (t : Tree) (good : Inc (a.value t) a.good) :
    a.Reach (a.rep a.zero a.zero a.zero) := by
  by_cases h : Inc a.C a.good
  · have e := (a.square a.initialSupports.1).1
    rw [a.resetZero h] at e
    have endp := (a.square e).1
    rw [a.resetZero h] at endp
    exact endp
  · have e := (a.square (a.mixedSimulation h t).1).1
    rw [a.resetZero good] at e
    have seed := (a.square e).1
    rw [a.resetC (fun i => ⟨_,⟨i,rfl⟩,a.sc i⟩ : a.Cover a.C) h] at seed
    have y := (a.square (a.pureSimulation seed t)).1
    rw [a.noResetRight] at y
    have z := (a.square y).1
    rw [a.resetZero good] at z
    exact z

theorem equivalence (laws : a.Laws) :
    (∃ u, ¬ a.Data (a.support u)) ↔ ∃ t, Inc (a.value t) a.good := by
  constructor
  · rintro ⟨u,hu⟩
    obtain ⟨x,_,hx,_⟩ := a.transfer laws u hu
    exact ⟨x,hx⟩
  · rintro ⟨t,ht⟩
    obtain ⟨u,hu⟩ := a.forward t ht
    exact ⟨u,by simp [hu,Data,rep,zero,Has]⟩

#print axioms decode
#print axioms transfer
#print axioms lower
#print axioms forward
#print axioms equivalence
end Source
end SyncCompiler

namespace SyncCompiler.Source
variable (a : Source)

inductive Atom (B : Type)
  | p | q | D (x : B) | L (x : B) | R (x : B)

def Holds (S : a.Fib) : Atom a.B → Prop
  | .p => S.p
  | .q => S.q
  | .D x => S.D x
  | .L x => S.L x
  | .R x => S.R x

def swap : Atom a.B → Atom a.B
  | .p => .q
  | .q => .p
  | x => x

open Classical in
noncomputable def beta (x y : a.B) : Atom a.B :=
  if a.good x then
    if a.good y then .p else .D (a.c (a.slot x))
  else if a.good y then .D (a.c (a.slot y))
  else .D (a.c (a.meet (a.slot x) (a.slot y)))

def lr (x y : a.B) : Atom a.B :=
  match a.ν x y with
  | none => .p
  | some z => .D z

open Classical in
noncomputable def rightPair (x y : a.B) : Atom a.B :=
  if a.slot x = a.slot y then .D (a.poison (a.slot x)) else .p

noncomputable def table : Atom a.B → Atom a.B → Atom a.B
  | .p, .D x | .D x, .p => .L x
  | .q, .D x | .D x, .q => .R x
  | .L x, .L y => a.beta x y
  | .L x, .R y | .R y, .L x => a.lr x y
  | .R x, .R y => a.rightPair x y
  | _, _ => .p

theorem table_comm (sym : ∀ i j, a.meet i j = a.meet j i) (x y : Atom a.B) :
    a.table x y = a.table y x := by
  cases x <;> cases y <;> simp only [table]
  · unfold beta; split <;> split <;> simp_all
  · unfold rightPair
    split
    · rename_i h; simp [h]
    · rename_i h; simp [Ne.symm h]

theorem toMul {S T : a.Fib} {x y} (hx : a.Holds S x) (hy : a.Holds T y) :
    a.Holds (a.mul S T) (a.table x y) := by
  cases x <;> cases y <;> simp only [table]
  all_goals first | trivial | exact .inl ⟨hy,hx⟩ | exact .inr ⟨hx,hy⟩ | skip
  · unfold beta; split
    · split
      · trivial
      · rename_i gx gy
        exact .inl ⟨_,_,hx,hy,.inl ⟨gx,gy,rfl⟩⟩
    · split
      · rename_i gx gy
        exact .inl ⟨_,_,hx,hy,.inr (.inl ⟨gx,gy,rfl⟩)⟩
      · rename_i gx gy
        exact .inl ⟨_,_,hx,hy,.inr (.inr ⟨gx,gy,rfl⟩)⟩
  · unfold lr; split
    · trivial
    · rename_i h
      exact .inr (.inl ⟨_,_,hx,hy,h⟩)
  · unfold lr; split
    · trivial
    · rename_i h
      exact .inr (.inr (.inl ⟨_,_,hy,hx,h⟩))
  · unfold rightPair; split
    · rename_i h
      exact .inr (.inr (.inr ⟨_,rfl,⟨_,hx,rfl⟩,⟨_,hy,h.symm⟩⟩))
    · trivial

theorem mulIff {S T : a.Fib} (hs : S.p ∨ S.q) (ht : T.p ∨ T.q) (z) :
    a.Holds (a.mul S T) z ↔
       ∃ x y, a.Holds S x ∧ a.Holds T y ∧ a.table x y = z := by
  constructor
  · cases z with
    | p =>
      intro _
      rcases hs with hp | hq <;> rcases ht with kp | kq
      · exact ⟨.p,.p,hp,kp,rfl⟩
      · exact ⟨.p,.q,hp,kq,rfl⟩
      · exact ⟨.q,.p,hq,kp,rfl⟩
      · exact ⟨.q,.q,hq,kq,rfl⟩
    | q => exact fun h => False.elim h
    | L z =>
      rintro (⟨hp,hz⟩ | ⟨hp,hz⟩)
      · exact ⟨.D z,.p,hz,hp,rfl⟩
      · exact ⟨.p,.D z,hp,hz,rfl⟩
    | R z =>
      rintro (⟨hq,hz⟩ | ⟨hq,hz⟩)
      · exact ⟨.D z,.q,hz,hq,rfl⟩
      · exact ⟨.q,.D z,hq,hz,rfl⟩
    | D z =>
      rintro (⟨x,y,hx,hy,o⟩|⟨x,y,hx,hy,h⟩|⟨x,y,hx,hy,h⟩|⟨i,hi,⟨x,hx,sx⟩,⟨y,hy,sy⟩⟩)
      · refine ⟨.L x,.L y,hx,hy,?_⟩
        rcases o with (⟨gx,gy,h⟩|⟨gx,gy,h⟩|⟨gx,gy,h⟩) <;> simp [table,beta,gx,gy,h]
      · exact ⟨.L x,.R y,hx,hy,by simp [table,lr,h]⟩
      · exact ⟨.R y,.L x,hy,hx,by simp [table,lr,h]⟩
      · exact ⟨.R x,.R y,hx,hy,by simp [table,rightPair,sx,sy,hi]⟩
  · rintro ⟨x,y,hx,hy,rfl⟩
    exact a.toMul hx hy

def Run : Term → Atom a.B → Prop
  | .x, _ => True
  | .w s, z => ∃ x, Run s x ∧ a.swap x = z
  | .f s t, z => ∃ x y, Run s x ∧ Run t y ∧ a.table x y = z

theorem runIff (laws : a.Laws) (t : Term) (z) :
    a.Run t z ↔ a.Holds (a.support t) z := by
  induction t generalizing z with
  | x => cases z <;> rfl
  | w t ih =>
    simp only [Run,support,ih]
    constructor
    · rintro ⟨x,hx,rfl⟩
      cases x <;> exact hx
    · intro hz
      exact ⟨a.swap z,by cases z <;> exact hz,by cases z <;> rfl⟩
  | f s t l r =>
    simp only [Run,support,l,r]
    exact (a.mulIff (a.decode laws s).anchor (a.decode laws t).anchor z).symm


def Singleton (t : Term) :=
  ∃ z, a.Run t z ∧ ∀ x, a.Run t x → x = z

theorem twoAnchors (t : Term) (hp : (a.support t).p) (hq : (a.support t).q) :
    a.Data (a.support t) := by
  induction t with
  | x => exact .inl ⟨a.c a.first,trivial⟩
  | w s ih => exact ih hq hp
  | f s t _ _ => exact False.elim hq

theorem singletonIff (laws : a.Laws) (t : Term) :
    a.Singleton t ↔ ¬ a.Data (a.support t) := by
  simp only [Singleton,a.runIff laws]
  have anchor := (a.decode laws t).anchor
  constructor
  · rintro ⟨z,_,uniq⟩
    have eq : ∀ x y, a.Holds (a.support t) x → a.Holds (a.support t) y → x = y :=
      fun x y hx hy => (uniq x hx).trans (uniq y hy).symm
    rintro (⟨x,hx⟩|⟨x,hx⟩|⟨x,hx⟩)
    · rcases anchor with p|q
      · cases eq .p (.D x) p hx
      · cases eq .q (.D x) q hx
    · rcases anchor with p|q
      · cases eq .p (.L x) p hx
      · cases eq .q (.L x) q hx
    · rcases anchor with p|q
      · cases eq .p (.R x) p hx
      · cases eq .q (.R x) q hx
  · intro nt
    have only (x) (hx : a.Holds (a.support t) x) : x = .p ∨ x = .q := by
      cases x with
      | p => exact .inl rfl
      | q => exact .inr rfl
      | D z => exact False.elim (nt (.inl ⟨z,hx⟩))
      | L z => exact False.elim (nt (.inr (.inl ⟨z,hx⟩)))
      | R z => exact False.elim (nt (.inr (.inr ⟨z,hx⟩)))
    rcases anchor with p|q
    · refine ⟨.p,p,fun x hx => ?_⟩
      rcases only x hx with rfl|rfl
      · rfl
      · exact False.elim (nt (a.twoAnchors t p hx))
    · refine ⟨.q,q,fun x hx => ?_⟩
      rcases only x hx with rfl|rfl
      · exact False.elim (nt (a.twoAnchors t hx q))
      · rfl

theorem compiler (laws : a.Laws) :
    (∃ u, a.Singleton u) ↔ ∃ t, Inc (a.value t) a.good := by
  simp only [a.singletonIff laws]
  exact a.equivalence laws

theorem compilerCosts (laws : a.Laws) (t : Term) (sync : a.Singleton t)
    (h k : Nat) (bound : ∀ v, Inc (a.value v) a.good → h ≤ v.h ∧ k ≤ v.k) :
    h+1 ≤ t.h ∧ 2*k ≤ t.k :=
  a.lower laws t ((a.singletonIff laws t).mp sync) h k bound

#print axioms table_comm
#print axioms runIff
#print axioms singletonIff
#print axioms compiler
#print axioms compilerCosts
end SyncCompiler.Source

namespace SyncCompiler.Source
variable (a : Source)

-- A fresh input occurrence at each leaf. Binary assignments form a product.
def Inputs : Term → Type
  | .x => Atom a.B
  | .w s => Inputs s
  | .f s t => Inputs s × Inputs t

noncomputable def evaluate : (t : Term) → a.Inputs t → Atom a.B
  | .x, i => i
  | .w s, i => a.swap (evaluate s i)
  | .f s t, i => a.table (evaluate s i.1) (evaluate t i.2)

theorem rangeIff (t : Term) (z : Atom a.B) :
    (∃ i : a.Inputs t, a.evaluate t i = z) ↔ a.Run t z := by
  induction t generalizing z with
  | x => exact ⟨fun _ => trivial, fun _ => ⟨z,rfl⟩⟩
  | w s ih =>
    constructor
    · rintro ⟨i,rfl⟩
      exact ⟨_,(ih _).mp ⟨i,rfl⟩,rfl⟩
    · rintro ⟨x,hx,rfl⟩
      obtain ⟨i,rfl⟩ := (ih x).mpr hx
      exact ⟨i,rfl⟩
  | f s t l r =>
    constructor
    · rintro ⟨i,rfl⟩
      exact ⟨_,_,(l _).mp ⟨i.1,rfl⟩,(r _).mp ⟨i.2,rfl⟩,rfl⟩
    · rintro ⟨x,y,hx,hy,rfl⟩
      obtain ⟨i,rfl⟩ := (l x).mpr hx
      obtain ⟨j,rfl⟩ := (r y).mpr hy
      exact ⟨(i,j),rfl⟩

def defaultInput : (t : Term) → a.Inputs t
  | .x => Atom.p
  | .w t => defaultInput t
  | .f s t => (defaultInput s,defaultInput t)

theorem constantIff (t : Term) :
    (∃ z, ∀ i, a.evaluate t i = z) ↔ a.Singleton t := by
  constructor
  · rintro ⟨z,all⟩
    refine ⟨z,(a.rangeIff t z).mp ⟨_,all (a.defaultInput t)⟩,fun x hx => ?_⟩
    obtain ⟨i,rfl⟩ := (a.rangeIff t x).mpr hx
    exact all i
  · rintro ⟨z,_,h⟩
    exact ⟨z,fun i => h _ ((a.rangeIff t _).mp ⟨i,rfl⟩)⟩

theorem assignmentCompiler (laws : a.Laws) :
   (∃ t z, ∀ i, a.evaluate t i = z) ↔ ∃ u, Inc (a.value u) a.good := by
  simp only [a.constantIff]
  exact a.compiler laws

#print axioms rangeIff
#print axioms constantIff
#print axioms assignmentCompiler
theorem diagonal (x : Atom a.B) : a.table (a.table x x) (a.table x x) = .p := by
  cases x with
  | L x => by_cases hx : a.good x <;> simp [table,beta,hx]
  | R x => simp [table,rightPair]
  | _ => rfl

theorem nonconstant :
    ∃ x y, a.table x x ≠ a.table y y := by
  exact ⟨.p,.R (a.c a.first),by simp [table,rightPair]⟩

#print axioms diagonal
#print axioms nonconstant

end SyncCompiler.Source
