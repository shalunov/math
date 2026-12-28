import IUReadRows
/-!
Real radii and exact sets of equivalence classes. No measurability of
the space of all subsets is used. Borelness is on the equivalence relation.
-/
noncomputable section
open scoped Classical
open SimpleGraph GH Finset MedianCore
namespace IUMedian
universe u
variable {X : Type u} {G : SimpleGraph X}
open Weiss MeasureTheory
open scoped ENat
variable [MeasurableSpace X]

variable {D r b : ℕ} {R T : ℝ} {E : X → X → Prop}

def cell (E : X → X → Prop) (y : X) := {z | E y z}

def Hits (G : SimpleGraph X) (R : ℝ) (x : X) (E : X → X → Prop) (C : Set X) :=
  ∃ y, Closed G R x y ∧ cell E y = C

structure BallPartition (G : SimpleGraph X) (D : ℕ) (R T : ℝ) (E : X → X → Prop) :
    Prop where
  eqv : Equivalence E
  inside : ∀ x y, E x y → G.Reachable x y
  diam : ∀ x y, E x y → (G.dist x y : ℝ) ≤ T
  classes : ∀ x, ∃ L : Finset (Set X), (∀ C, C ∈ L ↔ Hits G R x E C) ∧ L.card ≤ D+1

def RealAsdimLE (G : SimpleGraph X) (D : ℕ) :=
  ∀ R : ℝ, 0 < R → ∃ (T : ℝ) (E : X → X → Prop), 0 ≤ T ∧ BallPartition G D R T E

def RealBAsdimLE (G : SimpleGraph X) (D : ℕ) :=
  ∀ R : ℝ, 0 < R → ∃ (T : ℝ) (E : X → X → Prop), 0 ≤ T ∧ BorelRel E ∧ BallPartition G D R T E

def realAsdim (G : SimpleGraph X) := dimension (RealAsdimLE G)
def realAsdimB (G : SimpleGraph X) := dimension (RealBAsdimLE G)

omit [MeasurableSpace X] in
theorem cell_eq (e : Equivalence E) {x y : X} : cell E x = cell E y ↔ E x y := by
  constructor
  · intro h
    have t : y ∈ cell E y := e.refl _
    exact (show y ∈ cell E x from h.symm ▸ t)
  · intro h
    exact Set.ext fun _ => ⟨fun a => e.trans (e.symm h) a,fun a => e.trans h a⟩

omit [MeasurableSpace X] in
theorem Partition.count (p : Partition G D r b E) {x : X} {L : Finset (Set X)}
    (hit : ∀ C ∈ L, ∃ y, Near G r x y ∧ cell E y = C) : L.card ≤ D+1 := by
  choose a ha eq using fun C : ↥L => hit C.val C.property
  have one (C F : ↥L) (h : E (a C) (a F)) : C = F :=
    Subtype.ext ((eq C).symm.trans (((cell_eq p.eqv).mpr h).trans (eq F)))
  have inj : Function.Injective a := fun C F e => one C F (e ▸ p.eqv.refl _)
  have c : (L.attach.image a).card ≤ D+1 := by
    apply p.mult x
    · intro y hy
      obtain ⟨C,_,rfl⟩ := mem_image.mp hy
      exact ha C
    · intro y hy z hz h
      obtain ⟨C,_,rfl⟩ := mem_image.mp hy
      obtain ⟨F,_,rfl⟩ := mem_image.mp hz
      exact congrArg a (one C F h)
  rwa [card_image_of_injective _ inj,card_attach] at c

theorem Partition.real (B : BG G) (p : Partition G D r b E) (t : R ≤ (r : ℝ)) :
    BallPartition G D R b E := by
  refine ⟨p.eqv,fun _ _ e => near_reach (p.bounded _ _ e),
    fun _ _ e => (closed_nat.mpr (p.bounded _ _ e)).2,?_⟩
  intro x
  let L := ((B.ball r x).filter (Closed G R x)).image (cell E)
  have cover (C : Set X) : C ∈ L ↔ Hits G R x E C := by
    constructor
    · intro h
      obtain ⟨y,hy,k⟩ := mem_image.mp h
      exact ⟨y,(mem_filter.mp hy).2,k⟩
    · rintro ⟨y,h,rfl⟩
      have hy : y ∈ B.ball r x := B.ball_iff.mpr (closed_nat.mp ⟨h.1,h.2.trans t⟩)
      exact mem_image_of_mem _ (mem_filter.mpr ⟨hy,h⟩)
  refine ⟨L,cover,p.count (x:=x) ?_⟩
  intro C h
  obtain ⟨y,hy,k⟩ := (cover C).mp h
  exact ⟨y,closed_nat.mp ⟨hy.1,hy.2.trans t⟩,k⟩

omit [MeasurableSpace X] in
theorem BallPartition.discrete (p : BallPartition G D (r : ℝ) T E) :
    Partition G D r ⌈T⌉₊ E := by
  refine ⟨p.eqv,fun x y e => closed_ceil (r:=T) ⟨p.inside x y e,p.diam x y e⟩,?_⟩
  intro x A h sep
  obtain ⟨L,eq,c⟩ := p.classes x
  have sub : A.image (cell E) ⊆ L := by
    intro C hC
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hC
    exact (eq _).mpr ⟨y,closed_nat.mpr (h _ hy),rfl⟩
  have inj : Set.InjOn (cell E) A := fun y hy z hz e =>
    sep _ hy _ hz ((cell_eq p.eqv).mp e)
  rw [← card_image_of_injOn inj]
  exact (card_le_card sub).trans c

theorem real_asdim_iff (B : BG G) : RealAsdimLE G D ↔ AsdimLE G D := by
  constructor
  · intro h r hr
    obtain ⟨_,_,_,p⟩ := h r (by exact_mod_cast hr)
    exact ⟨_,_,p.discrete⟩
  · intro h R hR
    obtain ⟨b,_,p⟩ := h ⌈R⌉₊ (Nat.ceil_pos.mpr hR)
    exact ⟨b,_,by positivity,p.real B (Nat.le_ceil R)⟩

theorem real_borel_iff (B : BG G) : RealBAsdimLE G D ↔ BAsdimLE G D := by
  constructor
  · intro h r hr
    obtain ⟨_,_,_,m,p⟩ := h r (by exact_mod_cast hr)
    exact ⟨_,_,m,p.discrete⟩
  · intro h R hR
    obtain ⟨b,_,m,p⟩ := h ⌈R⌉₊ (Nat.ceil_pos.mpr hR)
    exact ⟨b,_,by positivity,m,p.real B (Nat.le_ceil R)⟩

theorem real_asdim_eq (B : BG G) : realAsdim G = asdim G :=
  congrArg dimension (funext fun _ => propext (real_asdim_iff B))

theorem real_borel_eq (B : BG G) : realAsdimB G = asdimB G :=
  congrArg dimension (funext fun _ => propext (real_borel_iff B))

end IUMedian
