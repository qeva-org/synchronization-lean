import Compiler
import Decision

/-! Sections 5.1 and 5.2. The reduction starts with completed deterministic
    components sharing m constants and one ordered binary symbol. A Fin k
    component index is distinct from the additional neutral slot. -/
namespace SyncIntersection
open SyncDecision SyncCompiler

structure System where
  I : Type
  first : I
  Q : I → Type
  op : ∀ i, Q i → Q i → Q i
  start : ∀ i, Q i
  final : ∀ i, Q i → Prop
  meet : I → I → I
  idem : ∀ i, meet i i = i

namespace System
variable (s : System)

-- The outer none means undefined. A defined slot carrying none is a poison.
open Classical in
noncomputable def pointStep (x y : Vector.Point s.Q) : Option (Vector.Point s.Q) :=
  if h : y.1 = x.1 then
    some ⟨x.1, Vector.combine s.op x.1 x.2 (h ▸ y.2)⟩
  else none

noncomputable def source : Source where
  B := Vector.Point s.Q
  I := s.I
  first := s.first
  slot z := z.1
  c i := ⟨i,some (s.start i)⟩
  poison i := ⟨i,none⟩
  sc _ := rfl
  sp _ := rfl
  good z := ∃ q, z.2 = some q ∧ s.final z.1 q
  bad i := by simp
  meet := s.meet
  idem := s.idem
  ν := s.pointStep

theorem cov {X : Vector.Pred s.Q} : s.source.Cover X ↔ Vector.Covers X := by
  constructor
  · intro h i
    obtain ⟨⟨j,x⟩,hx,hji⟩ := h i
    change j = i at hji
    subst j
    exact ⟨x,hx⟩
  · intro h i
    obtain ⟨x,hx⟩ := h i
    exact ⟨⟨i,x⟩,hx,rfl⟩

theorem image_eq (X Y : Vector.Pred s.Q) :
    s.source.image X Y = Vector.image s.op X Y := by
  funext z
  change Vector.Point s.Q at z
  apply propext
  constructor
  · rintro ⟨⟨i,x⟩,⟨j,y⟩,hx,hy,h⟩
    change s.pointStep ⟨i,x⟩ ⟨j,y⟩ = some z at h
    by_cases ij : j = i
    · subst j
      simp [pointStep] at h
      subst z
      exact ⟨x,y,hx,hy,rfl⟩
    · simp [pointStep,ij] at h
  · obtain ⟨i,z⟩ := z
    rintro ⟨x,y,hx,hy,h⟩
    refine ⟨⟨i,x⟩,⟨i,y⟩,hx,hy,?_⟩
    change s.pointStep ⟨i,x⟩ ⟨i,y⟩ = some ⟨i,z⟩
    change z = Vector.combine s.op i x y at h
    simp only [pointStep]
    exact congrArg (fun v => some (⟨i,v⟩ : Vector.Point s.Q)) h.symm

theorem laws : s.source.Laws := by
  constructor
  · intro X Y hx hy
    rw [s.image_eq, s.cov]
    exact Vector.covers s.op ((s.cov).mp hx) ((s.cov).mp hy)
  · intro X Y hx hy i h
    rw [s.image_eq]
    exact Vector.poison s.op ((s.cov).mp hx) ((s.cov).mp hy) i h

def code : Source.Tree → Normalize.Code
  | .e => .e
  | .g u v => .g (code u) (code v)

theorem onto (c : Normalize.Code) : ∃ t, code t = c := by
  induction c with
  | e => exact ⟨.e,rfl⟩
  | g x y l r =>
    obtain ⟨u,rfl⟩ := l
    obtain ⟨v,rfl⟩ := r
    exact ⟨.g u v,rfl⟩

theorem val_eq (t : Source.Tree) :
    s.source.value t = Vector.val s.op s.start (code t) := by
  induction t with
  | e =>
    funext z
    apply propext
    constructor
    · rintro ⟨i,rfl⟩
      rfl
    · obtain ⟨i,x⟩ := z
      intro h
      change x = some (s.start i) at h
      subst x
      exact ⟨i,rfl⟩
  | g x y l r => rw [Source.value,l,r,s.image_eq,code,Vector.val]

theorem accept (t : Source.Tree) :
    Inc (s.source.value t) s.source.good ↔
      ∀ i, s.final i (Vector.run s.op s.start i (code t)) := by
  rw [s.val_eq]
  exact Vector.accepted s.op s.start s.final (code t)

theorem language :
    (∃ c, ∀ i, s.final i (Vector.run s.op s.start i c)) ↔
    ∃ t z, ∀ x, s.source.evaluate t x = z := by
  rw [s.source.assignmentCompiler s.laws]
  constructor
  · rintro ⟨c,hc⟩
    obtain ⟨t,rfl⟩ := onto c
    exact ⟨t,(s.accept t).mpr hc⟩
  · rintro ⟨t,ht⟩
    exact ⟨code t,(s.accept t).mp ht⟩
end System

namespace Reduction
variable {k m : Nat} {Q : Fin k → Type}
    (constants : ∀ i, Fin m → Q i)
    (op : ∀ i, Q i → Q i → Q i)
    (final : ∀ i, Q i → Prop)

-- none is the neutral slot, placed last in the slot ordering.
def low : Option (Fin k) → Option (Fin k) → Option (Fin k)
  | none, y => y
  | x, none => x
  | some i, some j => some ⟨min i.val j.val, by omega⟩

theorem low_idem (i : Option (Fin k)) : low i i = i := by
  cases i <;> simp [low]

theorem low_comm (i j : Option (Fin k)) : low i j = low j i := by
  cases i <;> cases j <;> simp [low,Nat.min_comm]

def Carrier (Q : Fin k → Type) (m : Nat) : Option (Fin k) → Type
  | none => Unit
  | some i => Normalize.State m (Q i)

def start (Q : Fin k → Type) (m : Nat) : ∀ i, Carrier Q m i
  | none => ()
  | some _ => Normalize.State.root

def combine : ∀ i, Carrier Q m i → Carrier Q m i → Carrier Q m i
  | none => fun _ _ => ()
  | some i => Normalize.step (constants i) (op i)

def good (m : Nat) : ∀ i, Carrier Q m i → Prop
  | none => fun _ => True
  | some i => fun z => ∃ q, z = Normalize.State.value q ∧ final i q

def sys : System where
  I := Option (Fin k)
  first := none
  Q := Carrier Q m
  op := combine constants op
  start := start Q m
  final := good final m
  meet := low
  idem := low_idem

noncomputable def target := (sys constants op final).source

theorem run_eq (i : Fin k) (t : Normalize.Code) :
    Vector.run (combine constants op) (start Q m) (some i) t =
      Normalize.eval (constants i) (op i) t := by
  induction t with
  | e => rfl
  | g u v l r => rw [Vector.run,l,r]; rfl

theorem intersection_iff (head : Fin k) :
    (∃ u : Normalize.Old m, ∀ i, final i (Normalize.oldEval (constants i) (op i) u)) ↔
    ∃ t z, ∀ x, (target constants op final).evaluate t x = z := by
  unfold target
  rw [Normalize.common head constants op final, ← System.language]
  constructor
  · rintro ⟨t,ht⟩
    refine ⟨t,?_⟩
    intro i
    change Option (Fin k) at i
    cases i with
    | none => trivial
    | some i =>
      change good final m (some i)
        (Vector.run (combine constants op) (start Q m) (some i) t)
      rw [run_eq]
      exact ht i
  · rintro ⟨t,ht⟩
    refine ⟨t,fun i => ?_⟩
    have hi := ht (some i)
    change good final m (some i)
      (Vector.run (combine constants op) (start Q m) (some i) t) at hi
    rw [run_eq] at hi
    exact hi

theorem constraints :
    let a := target constants op final
    (∀ x y, a.table x y = a.table y x) ∧
    (∃ x y, a.table x x ≠ a.table y y) ∧
    (∀ x, a.table (a.table x x) (a.table x x) = .p) := by
  intro a
  exact ⟨a.table_comm low_comm,a.nonconstant,a.diagonal⟩

#print axioms intersection_iff
#print axioms constraints
end Reduction
end SyncIntersection

namespace SyncIntersection.Reduction
open SyncDecision
variable {k m : Nat} {Q : Fin k → Type}
  (constants : ∀ i, Fin m → Option (Q i))
  (op : ∀ i, Q i → Q i → Option (Q i))
  (final : ∀ i, Q i → Prop)

-- A missing transition and both cases of an inherited sink reject.
def totalOp (i : Fin k) : Option (Q i) → Option (Q i) → Option (Q i)
  | some x, some y => op i x y
  | _, _ => none

def totalFinal (i : Fin k) (q : Option (Q i)) :=
  ∃ x, q = some x ∧ final i x

inductive Runs (i : Fin k) : Normalize.Old m → Q i → Prop
  | leaf {j x} : constants i j = some x → Runs i (.const j) x
  | node {l r x y z} : Runs i l x → Runs i r y → op i x y = some z →
      Runs i (.branch l r) z

theorem completion (i : Fin k) (u : Normalize.Old m) (q : Q i) :
    Runs constants op i u q ↔
    Normalize.oldEval (constants i) (totalOp op i) u = some q := by
  induction u generalizing q with
  | const j =>
    constructor
    · intro h; cases h with | leaf hx => exact hx
    · exact fun h => .leaf h
  | branch l r hl hr =>
    rw [Normalize.oldEval]
    constructor
    · intro h
      cases h with
      | node h1 h2 h3 =>
        rw [(hl _).mp h1, (hr _).mp h2]
        exact h3
    · cases hx : Normalize.oldEval (constants i) (totalOp op i) l with
      | none => simp [totalOp]
      | some x =>
        cases hy : Normalize.oldEval (constants i) (totalOp op i) r with
        | none => simp [totalOp]
        | some y => exact fun h => .node ((hl _).mpr hx) ((hr _).mpr hy) h

theorem partial_intersection_iff (head : Fin k) :
    (∃ u : Normalize.Old m, ∀ i, ∃ q, Runs constants op i u q ∧ final i q) ↔
    ∃ t z, ∀ x, (target constants (totalOp op) (totalFinal final)).evaluate t x = z := by
  rw [← intersection_iff constants (totalOp op) (totalFinal final) head]
  simp only [completion,totalFinal]

#print axioms partial_intersection_iff
end SyncIntersection.Reduction
