import Compiler
import Cost

/-! Connect the actual fiber recurrences to the score induction. The counter
is abstracted by its clean trajectory, first arrival and equal-input rigidity.
No hypothesis concerns a target cost, target tree shape or target scores. -/
namespace Synchronization.Bridge
open SyncCompiler SyncCompiler.Source Synchronization.Cost
open Classical
noncomputable section
set_option maxHeartbeats 1000000

theorem least (p : Nat → Prop) (n : Nat) (h : p n) :
    ∃ m, p m ∧ ∀ j, p j → m ≤ j := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases smaller : ∃ j, j < n ∧ p j
    · obtain ⟨j,hj,hp⟩ := smaller
      exact ih j hj hp
    · exact ⟨n,h,fun j hp => Nat.le_of_not_gt (fun hj => smaller ⟨j,hj,hp⟩)⟩

structure Orbit (a : Source) (L : Nat) where
  positive : 0 < L
  laws : a.Laws
  path : Nat → SyncCompiler.Sub a.B
  start : path 0 = a.C
  next : ∀ j, a.image (path j) (path j) = path (j+1)
  first : ∀ j, Inc (path j) a.good → L ≤ j
  rigid : ∀ {X Y}, a.Cover X → a.Cover Y → a.Clean (a.image X Y) → X = Y

namespace Orbit
variable {a : Source} {L : Nat} (o : Orbit a L)

def Hit (X : SyncCompiler.Sub a.B) (j : Nat) := j = L ∨ Inc (o.path j) X
def index (X : SyncCompiler.Sub a.B) := choose (least (o.Hit X) L (.inl rfl))
theorem spec (X : SyncCompiler.Sub a.B) :
    o.Hit X (o.index X) ∧ ∀ j, o.Hit X j → o.index X ≤ j :=
  choose_spec (least (o.Hit X) L (.inl rfl))
def score (X : SyncCompiler.Sub a.B) :=
  if Has X then (if a.Clean X then 2 * o.index X + 1 else 0) else 2*L+2

variable {X Y Z : SyncCompiler.Sub a.B}
theorem cap (X : SyncCompiler.Sub a.B) : o.index X ≤ L := (o.spec X).2 L (.inl rfl)
theorem bound (X : SyncCompiler.Sub a.B) : o.score X ≤ 2*L+2 := by
  have := o.cap X
  unfold score; split <;> try split <;> omega
  omega

theorem nonempty (X : SyncCompiler.Sub a.B) : o.score X < 2*L+2 ↔ Has X := by
  have := o.cap X
  by_cases h : Has X
  · simp only [score,if_pos h]; split <;> exact iff_of_true (by omega) h
  · simp [score,h]

theorem top (X : SyncCompiler.Sub a.B) : o.score X = 2*L+2 ↔ ¬ Has X := by
  have v := o.bound X
  rw [← o.nonempty X]
  omega

theorem clean (X : SyncCompiler.Sub a.B) : 0 < o.score X ↔ a.Clean X := by
  by_cases h : Has X
  · by_cases c : a.Clean X <;> simp [score,h,c]
  · have c : a.Clean X := fun i hi => h ⟨_,hi⟩
    simp [score,h,c]

theorem anti (sub : Inc X Y) : o.score Y ≤ o.score X := by
  by_cases e : Has X
  · obtain ⟨t,ht⟩ := e
    have ex : Has X := ⟨t,ht⟩
    have ey : Has Y := ⟨t,sub ht⟩
    by_cases c : a.Clean Y
    · have d : a.Clean X := fun i hi => c i (sub hi)
      have cmp : o.index Y ≤ o.index X := by
        apply (o.spec Y).2
        rcases (o.spec X).1 with j|j
        · exact .inl j
        · exact .inr fun _ hx => sub (j hx)
      simp only [score,if_pos ex,if_pos ey,if_pos c,if_pos d]
      omega
    · simp [score,ey,c]
  · rw [(o.top X).2 e]
    exact o.bound Y

theorem seed (h : Inc a.C X) : o.score X ≤ 1 := by
  have e : Has X := ⟨_,h ⟨a.first,rfl⟩⟩
  have i := (o.spec X).2 0 (.inr (by rw [o.start]; exact h))
  simp only [score,if_pos e]; split <;> omega

theorem final (h : Inc X a.good) : 2*L+1 ≤ o.score X := by
  have c : a.Clean X := fun i hi => a.bad i (h hi)
  have i : L ≤ o.index X := by
    rcases (o.spec X).1 with j|j
    · exact Nat.le_of_eq j.symm
    · exact o.first _ (fun _ hx => h (j hx))
  simp only [score,if_pos c]; split <;> omega

theorem advance (cx : a.Cover X) (cy : a.Cover Y) (sub : Inc (a.image X Y) Z)
    (hz : 1 < o.score Z) : 3 ≤ o.score Z ∧ o.score Z < 2*L+2 ∧
      o.score Z ≤ o.score X + 2 ∧ o.score Z ≤ o.score Y + 2 := by
  have cz := (o.clean Z).mp (by omega)
  have eq := o.rigid cx cy (fun i hi => cz i (sub hi))
  subst Y
  have px := (o.clean X).mpr (fun i hi => cz i (sub (o.laws.persist cx cx i (.inl hi))))
  obtain ⟨t,ht,_⟩ := o.laws.cover cx cx a.first
  have ez : Has Z := ⟨t,sub ht⟩
  have ex : Has X := by obtain ⟨v,hv,_⟩ := cx a.first; exact ⟨v,hv⟩
  have hx := (o.clean X).mp px
  have idx : o.index Z ≤ o.index X + 1 := by
    rcases (o.spec X).1 with j|j
    · have := o.cap Z; omega
    · apply (o.spec Z).2
      right
      rw [← o.next]
      rintro z ⟨u,v,hu,hv,uv⟩
      exact sub ⟨u,v,j hu,j hv,uv⟩
  have lim := o.cap Z
  simp only [score,if_pos ez,if_pos ex,if_pos cz,if_pos hx] at hz ⊢
  omega

def profile (S : a.Fib) : P :=
  ⟨o.score S.D, o.score S.L, o.score S.R, if S.p then 0 else 1, if S.q then 0 else 1⟩

theorem valid (S : a.Fib) (anc : S.p ∨ S.q) : Valid (2*L+2) (o.profile S) := by
  refine ⟨o.bound _,o.bound _,o.bound _,?_⟩
  simp only [profile]
  split <;> split <;> simp_all

theorem row {S U V : a.Fib} {h k i m}
    (s : a.Invariant S h k) (u : a.Invariant U i m)
    (left : U.p → Inc S.D V.L) (right : U.q → Inc S.D V.R)
    (none : ¬ Has S.L → ¬ Has S.R → ¬ Has V.D)
    (reset : Inc (a.reset S.L U.L) V.D)
    (rr : Inc (a.rr S.R U.R) V.D)
    (mix : Inc (a.image U.L S.R) V.D) :
    Row (2*L+2) (o.profile S) (o.profile U) (o.profile V) := by
  have poison : Has S.R → Has U.R → o.score V.D = 0 := by
    intro sr ur
    obtain ⟨x,hx,xi⟩ := (s.R sr).1 a.first
    obtain ⟨y,hy,yi⟩ := (u.R ur).1 a.first
    have bad := rr (show a.rr S.R U.R (a.poison a.first) from
      ⟨a.first,rfl,⟨x,hx,xi⟩,⟨y,hy,yi⟩⟩)
    have f : ¬ 0 < o.score V.D := fun e => (o.clean V.D).mp e a.first bad
    omega
  constructor <;> simp only [profile,P.b]
  · intro hu; exact o.anti (left (by split at hu <;> simp_all))
  · intro hu; exact o.anti (right (by split at hu <;> simp_all))
  · intro l r; exact (o.top _).mpr (none ((o.top _).mp l) ((o.top _).mp r))
  · intro sr ur; exact poison ((o.nonempty _).mp sr) ((o.nonempty _).mp ur)
  · intro dirty small
    have sr := (o.nonempty S.R).mp (by omega)
    by_cases ur : Has U.R
    · exact poison sr ur
    have big := (o.top _).mpr ur
    have ul := (o.nonempty U.L).mp (by omega)
    have f : ¬ 0 < o.score V.D := by
      intro pos
      have c := (o.clean _).mp pos
      have cr : a.Clean S.R := fun j hj => c j (mix
        (o.laws.persist (u.L ul).1 (s.R sr).1 j (.inr hj)))
      have := (o.clean _).mpr cr
      omega
    omega
  · intro d sl ul
    have cs := (s.L ((o.nonempty _).mp sl)).1
    have cu := (u.L ((o.nonempty _).mp ul)).1
    by_cases g : Inc S.L a.good ∧ Inc U.L a.good
    · have := o.final g.1
      omega
    · have sub := a.reset_bad cs cu g
      have := o.seed (X:=V.D) (fun _ hx => reset (sub hx))
      omega
  · intro d sr ul
    have h := o.advance (u.L ((o.nonempty _).mp ul)).1 (s.R ((o.nonempty _).mp sr)).1 mix d
    omega

theorem run (t : Term) : Run (2*L+2) (o.profile (a.support t)) t.h t.k := by
  induction t with
  | x =>
    have e : o.score (fun _ => True) = 0 := by
      have c : ¬ a.Clean (fun _ => True) := fun h => h a.first trivial
      simp [score,c]; exact ⟨a.poison a.first,trivial⟩
    simp only [support,Term.h,Term.k,profile,e,if_true]
    exact Run.leaf
  | w t ih =>
    simp only [support,Term.h,Term.k,Nat.add_comm 1]
    exact Run.unary ih
  | f t u ht hu =>
    simp only [support,Term.h,Term.k,Nat.add_comm 1]
    have it := a.decode o.laws t
    have iu := a.decode o.laws u
    apply Run.binary ht hu (o.valid _ (.inl trivial)) (by simp [profile,mul])
    · apply o.row it iu
      · exact fun a _ b => Or.inl ⟨a,b⟩
      · exact fun a _ b => Or.inl ⟨a,b⟩
      · rintro l r ⟨z,(⟨x,y,h,_,_⟩|⟨x,y,h,_,_⟩|⟨x,y,_,h,_⟩|⟨j,_,⟨v,h,_⟩,_⟩)⟩
        · exact l ⟨_,h⟩
        · exact l ⟨_,h⟩
        · exact r ⟨_,h⟩
        · exact r ⟨_,h⟩
      · exact fun _ h => Or.inl h
      · exact fun _ h => Or.inr (Or.inr (Or.inr h))
      · exact fun _ h => Or.inr (Or.inr (Or.inl h))
    · apply o.row iu it
      · exact fun a _ b => Or.inr ⟨a,b⟩
      · exact fun a _ b => Or.inr ⟨a,b⟩
      · rintro l r ⟨z,(⟨x,y,_,h,_⟩|⟨x,y,_,h,_⟩|⟨x,y,h,_,_⟩|⟨j,_,_,⟨v,h,_⟩⟩)⟩
        · exact l ⟨_,h⟩
        · exact r ⟨_,h⟩
        · exact l ⟨_,h⟩
        · exact r ⟨_,h⟩
      · intro z h
        by_cases g : Inc (a.support t).L a.good ∧ Inc (a.support u).L a.good
        · exact False.elim (a.reset_good g.symm ⟨z,h⟩)
        have incl := a.reset_upper h
        obtain ⟨x,y,hx,hy,_⟩ := id h
        exact Or.inl (a.reset_bad (it.L ⟨y,hy⟩).1 (iu.L ⟨x,hx⟩).1 g incl)
      · rintro z ⟨j,h,v,w⟩
        exact Or.inr (Or.inr (Or.inr ⟨j,h,w,v⟩))
      · exact fun _ h => Or.inr (Or.inl h)

theorem lemma34 (t : Term) : Bound (2*L+2) (o.profile (a.support t)) t.h t.k :=
  simultaneous (by have := o.positive; omega) (o.run t)

include o in
theorem lower (t : Term) (sync : ¬ a.Data (a.support t)) :
    4*L+6 ≤ t.h ∧ 2^(2*L+6) ≤ t.k := by
  apply singleton o.positive (o.run t)
  · exact (o.top _).mpr fun e => sync (.inl e)
  · exact (o.top _).mpr fun e => sync (.inr (.inl e))
  · exact (o.top _).mpr fun e => sync (.inr (.inr e))

#print axioms lemma34
#print axioms lower
end Orbit
end
end Synchronization.Bridge
