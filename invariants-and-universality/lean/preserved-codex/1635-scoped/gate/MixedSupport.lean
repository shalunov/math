import MixedProjection

/-! # Exact support of Boolean names in the prescribed mixed product

An event is supported on a cut precisely when all conditions with identical
restriction agree on it. At every stage the events from that stage are the
fixed points of the least supported upper approximation. Pullback preserves
the original tree of a name and its Boolean atomic assertions.
-/

set_option autoImplicit false
set_option warningAsError true

universe u v
namespace MixedSupport
open Set Order Cardinal EastonGround EastonBV EastonBV.Name

namespace Projection
variable {P Q R : Type u} [Preorder P] [Preorder Q] [Preorder R]
variable (e : Projection P Q)

/-- Only the weights of the source name change. -/
def name (e : Projection P Q) : Name (PosetRO Q) → Name (PosetRO P)
  | .sup I f a => .sup I (fun i => name e (f i)) (fun i => e.pull (a i))

theorem name_comp (f : Projection Q R) (x : Name (PosetRO R)) :
    (e.comp f).name x = e.name (f.name x) := by
  induction x with
  | sup I g a ih => simp only [name,ih,pull_comp]

theorem name_beq (x y : Name (PosetRO Q)) :
    beq (e.name x) (e.name y) = e.pull (beq x y) := by
  induction x generalizing y with
  | sup I f a ih =>
    cases y with
    | sup J g b =>
      simp only [name,beq,ih,pull_inf,pull_iInf,pull_iSup,pull_himp]

theorem name_mem (x y : Name (PosetRO Q)) :
    mem (e.name x) (e.name y) = e.pull (mem x y) := by
  cases y with
  | sup J g b => simp only [name,mem,idx,item,weight,name_beq,pull_iSup,pull_inf]

theorem name_sub (x y : Name (PosetRO Q)) :
    sub (e.name x) (e.name y) = e.pull (sub x y) := by
  cases x with
  | sup I f a => simp only [name,sub,idx,item,weight,name_mem,pull_iInf,pull_himp]

theorem name_check (x : PSet.{u}) : e.name (check x) = check x := by
  induction x with
  | mk I f ih => simp only [check,name,ih,pull_top]

theorem name_checkedPair (x y : PSet.{u}) :
    e.name (pair (check x) (check y)) = pair (check x) (check y) := by
  rw [← check_groundPair,name_check,check_groundPair]

theorem name_graphMatrix {X : Type u} (L : X → PSet.{u}) (G : X → X → PosetRO Q) :
    e.name (graphMatrix L G) = graphMatrix L (fun i j => e.pull (G i j)) := by
  simp only [graphMatrix,name,name_checkedPair]

theorem name_edge (x y : PSet.{u}) (G : Name (PosetRO Q)) :
    mem (pair (check x) (check y)) (e.name G) =
      e.pull (mem (pair (check x) (check y)) G) := by
  rw [← name_mem,name_checkedPair]

def Supported (b : PosetRO P) : Prop :=
  ∀ p q, e.read p = e.read q → (condition p ≤ b ↔ condition q ≤ b)

def project (b : PosetRO P) : PosetRO Q :=
  ⨆ p : roSet b, condition (e.read p.val)

theorem project_le_iff (b : PosetRO P) (a : PosetRO Q) :
    e.project b ≤ a ↔ b ≤ e.pull a := by
  rw [project,iSup_le_iff]
  constructor
  · intro h p hp
    exact (condition_le_iff _ _).1 ((e.read_condition p a).2 (h ⟨p,hp⟩))
  · intro h p
    exact (e.read_condition p.val a).1 ((condition_le_iff _ _).2 (h p.property))

theorem project_pull (a : PosetRO Q) : e.project (e.pull a) = a := by
  exact le_antisymm ((e.project_le_iff _ _).2 le_rfl)
    (e.pull_le_pull.1 ((e.project_le_iff _ _).1 le_rfl))

def saturate (b : PosetRO P) := e.pull (e.project b)

theorem le_saturate (b : PosetRO P) : b ≤ e.saturate b :=
  (e.project_le_iff _ _).1 le_rfl

theorem saturate_idem (b : PosetRO P) : e.saturate (e.saturate b) = e.saturate b := by
  rw [saturate,saturate,project_pull]

theorem supported_pull (a : PosetRO Q) : e.Supported (e.pull a) := by
  intro p q h
  rw [e.read_condition,e.read_condition,h]

theorem supported_iff_fixed (b : PosetRO P) : e.Supported b ↔ e.saturate b = b := by
  constructor
  · intro h
    refine le_antisymm ?_ (e.le_saturate b)
    rw [saturate,project,pull_iSup]
    apply iSup_le
    intro p q hq
    apply (regularize_roSet b q).1
    intro r hr
    have ht : e.read q ∈ roSet (condition (e.read p.val)) := hq
    obtain ⟨s,hs,hsp⟩ :=
      (lower_mem_double (principalDown Q (e.read p.val)) _).1 ht _ (e.mono hr)
    obtain ⟨w,hw,hw'⟩ := e.lift r s hs
    obtain ⟨v,hv,hv'⟩ := e.lift p.val s hsp
    exact ⟨w,hw,(condition_le_iff _ _).1 ((h v w (hv'.trans hw'.symm)).1
      ((condition_mono hv).trans ((condition_le_iff _ _).2 p.property)))⟩
  · intro h
    rw [← h]
    exact e.supported_pull _

theorem supported_iff_range (b : PosetRO P) :
    e.Supported b ↔ ∃ a : PosetRO Q, e.pull a = b := by
  constructor
  · exact fun h => ⟨e.project b,(e.supported_iff_fixed b).1 h⟩
  · rintro ⟨a,rfl⟩
    exact e.supported_pull a

end Projection

end MixedSupport

namespace MixedSupport
open Set Order Cardinal EastonGround

variable {I : Type u} (Q : I → Type u) [∀ i, Preorder (Q i)] [∀ i, Nonempty (Q i)]

/-- Restrict a stage to any of its own earlier stages. -/
noncomputable def transition {A B : Set I} (h : A ⊆ B) :
    Projection (Cut Q B) (Cut Q A) where
  read p i := p ⟨i,h i.property⟩
  mono := fun _ _ hp i => hp _
  lift := by
    classical
    intro p q hq
    refine ⟨fun i => if hi : i.val ∈ A then q ⟨i,hi⟩ else p i,?_,?_⟩
    · intro i
      dsimp only
      split
      · exact hq ⟨i,by assumption⟩
      · exact le_rfl
    · funext i
      exact dite_eq_left i.property
  onto := by
    classical
    intro q
    refine ⟨fun i => if hi : i.val ∈ A then q ⟨i,hi⟩ else Classical.choice inferInstance,?_⟩
    funext i
    exact dite_eq_left i.property

theorem transition_comp {A B C : Set I} (h : A ⊆ B) (k : B ⊆ C) :
    (transition Q k).comp (transition Q h) = transition Q (h.trans k) := rfl

theorem restrict_comp {A B : Set I} (h : A ⊆ B) :
    (restrict Q B).comp (transition Q h) = restrict Q A := rfl

theorem restrict_coordinate (A : Set I) (i : A) :
    (restrict Q A).comp (coordinate (fun j : A => Q j) i) = coordinate Q i.val := rfl

theorem supported_mono {A B : Set I} (h : A ⊆ B) {b : PosetRO ((i : I) → Q i)}
    (ha : (restrict Q A).Supported b) : (restrict Q B).Supported b := by
  intro p q hpq
  exact ha p q (congrArg (transition Q h).read hpq)

theorem supported_inter {A B : Set I} {b : PosetRO ((i : I) → Q i)}
    (ha : (restrict Q A).Supported b) (hb : (restrict Q B).Supported b) :
    (restrict Q (A ∩ B)).Supported b := by
  classical
  intro p q hpq
  let r : (i : I) → Q i := fun i => if i ∈ A then p i else q i
  refine (ha p r ?_).trans (hb r q ?_)
  · funext i
    exact (ite_eq_left i.property).symm
  · funext i
    change (if i.val ∈ A then p i else q i) = q i
    split
    · exact congrFun hpq ⟨i,by exact ⟨by assumption,i.property⟩⟩
    · rfl

/-- Full support matters at a limit. A coherent family over an arbitrary
cover has a unique condition on its union, with *all* original values,
even if no single bounded cut contains the union of the supports. -/
theorem limit_amalgamation {J : Type u} (A : J → Set I) (p : ∀ j, Cut Q (A j))
    (coh : ∀ (j k : J) (i : I) (hj : i ∈ A j) (hk : i ∈ A k), p j ⟨i,hj⟩ = p k ⟨i,hk⟩) :
    ∃! q : Cut Q (⋃ j, A j), ∀ j, (transition Q (subset_iUnion A j)).read q = p j := by
  classical
  have cover (i : (⋃ j, A j)) : ∃ j, i.val ∈ A j := Set.mem_iUnion.mp i.property
  choose f hf using cover
  let q : Cut Q (⋃ j, A j) := fun i => p (f i) ⟨i,hf i⟩
  refine ⟨q,?_,?_⟩
  · intro j
    funext i
    exact coh _ j i _ _
  · intro r hr
    funext i
    exact congrFun (hr (f i)) ⟨i,hf i⟩

/-- A single strengthening in an arbitrary, possibly unbounded set of
sites can be performed with every complementary coordinate untouched. -/
theorem lift_unchanged (A : Set I) (p : (i : I) → Q i) (q : Cut Q A)
    (hq : q ≤ (restrict Q A).read p) :
    ∃ r ≤ p, (restrict Q A).read r = q ∧ ∀ i ∉ A, r i = p i := by
  classical
  refine ⟨fun i => if hi : i ∈ A then q ⟨i,hi⟩ else p i,?_,?_,?_⟩
  · intro i
    dsimp only
    split
    · exact hq ⟨i,by assumption⟩
    · exact le_rfl
  · funext i
    exact dite_eq_left i.property
  · intro i hi
    exact dite_eq_right hi

end MixedSupport
