import IUNormalRows

/-!
One atom at the least point of each finite class, weighted by
the positive part of r minus the distance to the class. The cap
in distTo also covers classes in other components.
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
variable [StandardBorelSpace X]

namespace Taper
variable {r b D R : ℕ} {E : X → X → Prop} {x y z : X}

def lowest (E : X → X → Prop) (x : X) :=
  ∀ y, E x y → embeddingReal X x ≤ embeddingReal X y

theorem lowest_eq (a : Equivalence E) (hx : lowest E x) (hy : lowest E y) (e : E x y) :
    x = y := (measurableEmbedding_embeddingReal X).injective
      (le_antisymm (hx y e) (hy x (a.symm e)))

theorem lowest_m (B : BG G) (m : BorelRel E) (p : Partition G D r b E) :
    Borel (lowest E) := by
  let f := embeddingReal X
  have h : Borel (fun x => ∃ y, E x y ∧ ¬ f x ≤ f y) :=
    Quant.ex B.quant measurable_id (P:=fun x y => E x y ∧ ¬ f x ≤ f y)
      (fun _ _ q => near_reach (p.bounded _ _ q.1))
      (Borel.and m (Borel.not (measurableSet_le
        ((measurable_embeddingReal X).comp measurable_fst)
        ((measurable_embeddingReal X).comp measurable_snd))))
  exact h.not.congr fun _ => by simp [f,lowest]

def condition (G : SimpleGraph X) (E : X → X → Prop) (r : ℕ) (x z : X) (n : ℕ) :=
  n = r ∨ ∃ v, Near G n x v ∧ E v z

omit [MeasurableSpace X] [StandardBorelSpace X] in
theorem cap_choice (G : SimpleGraph X) (E : X → X → Prop) (r : ℕ) (x z : X) :
    ∃ n, condition G E r x z n := ⟨r,.inl rfl⟩

def distTo (G : SimpleGraph X) (E : X → X → Prop) (r : ℕ) (x z : X) :=
  Nat.find (cap_choice G E r x z)

theorem dist_m (B : BG G) (m : BorelRel E) (r : ℕ) :
    Measurable (fun p : X × X => distTo G E r p.1 p.2) := by
  apply measurable_find (p:=fun (p : X × X) n => condition G E r p.1 p.2 n)
  intro n
  refine (borel_const (n=r)).or ?_
  exact Quant.ex B.quant measurable_fst (P:=fun p v => Near G n p.1 v ∧ E v p.2)
    (fun _ _ h => near_reach h.1)
    (((B.near _).pull measurable_fst.fst measurable_snd).and
      (m.pull measurable_snd measurable_fst.snd))

omit [MeasurableSpace X] [StandardBorelSpace X] in
theorem dist_lip (h : Near G R x y) : distTo G E r x z ≤ R + distTo G E r y z := by
  have q : condition G E r y z (distTo G E r y z) := Nat.find_spec (cap_choice _ _ _ _ _)
  rcases q with a|⟨v,hv,t⟩
  · rw [a]
    exact (Nat.find_min' (cap_choice G E r x z) (.inl rfl)).trans (Nat.le_add_left _ _)
  · exact Nat.find_min' (cap_choice G E r x z) (.inr ⟨v,near_add h hv,t⟩)

def w (G : SimpleGraph X) (E : X → X → Prop) (r : ℕ) (x z : X) : ℝ :=
  if lowest E z then ↑(r - distTo G E r x z) else 0

theorem w_pos (G : SimpleGraph X) (E : X → X → Prop) (r : ℕ) (x z : X) :
    0 ≤ w G E r x z := by
  unfold w
  split <;> positivity

theorem w_m (B : BG G) (m : BorelRel E) (p : Partition G D r b E) :
    Measurable (fun u : X × X => w G E r u.1 u.2) :=
  Measurable.ite ((lowest_m B m p).comp measurable_snd)
    ((measurable_of_countable (fun n => ((r - n : ℕ) : ℝ))).comp (dist_m B m r)) measurable_const

theorem w_lip (E : X → X → Prop) (r : ℕ) (h : Near G R x y) (z : X) :
    |w G E r x z - w G E r y z| ≤ (R : ℝ) := by
  have a : distTo G E r x z ≤ R + distTo G E r y z := dist_lip h
  have c : distTo G E r y z ≤ R + distTo G E r x z := dist_lip (near_symm h)
  unfold w
  split
  · rw [abs_sub_le_iff, sub_le_iff_le_add, sub_le_iff_le_add]
    exact_mod_cast (show (r - distTo G E r x z ≤ R + (r - distTo G E r y z)) ∧
      (r - distTo G E r y z ≤ R + (r - distTo G E r x z)) from by omega)
  · simp

theorem witness (h : w G E r x z ≠ 0) : lowest E z ∧ ∃ v, Near G r x v ∧ E v z := by
  unfold w at h
  split at h
  next t =>
    refine ⟨t,?_⟩
    have l : distTo G E r x z < r := by
      by_contra! e
      simp [Nat.sub_eq_zero_of_le e] at h
    have q : condition G E r x z (distTo G E r x z) := Nat.find_spec (cap_choice _ _ _ _ _)
    obtain ⟨v,hv,b⟩ := q.resolve_left l.ne
    exact ⟨v,near_mono hv l.le,b⟩
  · exact (h rfl).elim

def bag (B : BG G) (E : X → X → Prop) (r b : ℕ) (x : X) :=
  (B.ball (r+b) x).filter (fun z => w G E r x z ≠ 0)

theorem bag_iff (B : BG G) (p : Partition G D r b E) :
    z ∈ bag B E r b x ↔ w G E r x z ≠ 0 := by
  refine ⟨fun h => (mem_filter.mp h).2,?_⟩
  intro h
  obtain ⟨_,v,l,e⟩ := witness h
  exact mem_filter.mpr ⟨B.ball_iff.mpr (near_add l (p.bounded _ _ e)),h⟩

theorem size (B : BG G) (p : Partition G D r b E) (x : X) :
    (bag B E r b x).card ≤ D+1 := by
  let S := bag B E r b x
  have ex (z : ↥S) := (witness ((bag_iff B p).mp z.property)).2
  choose a ha ea using ex
  have one (z t : ↥S) (e : E (a z) (a t)) : z = t := by
    apply Subtype.ext
    exact lowest_eq p.eqv (witness ((bag_iff B p).mp z.property)).1
      (witness ((bag_iff B p).mp t.property)).1
      (p.eqv.trans (p.eqv.symm (ea z)) (p.eqv.trans e (ea t)))
  have inj : Function.Injective a := fun z t e => one z t (e ▸ p.eqv.refl _)
  have bnd : (S.attach.image a).card ≤ D+1 := by
    apply p.mult x
    · intro y h
      obtain ⟨u,_,rfl⟩ := mem_image.mp h
      exact ha u
    · intro y hy z hz e
      obtain ⟨u,_,rfl⟩ := mem_image.mp hy
      obtain ⟨v,_,rfl⟩ := mem_image.mp hz
      exact congrArg a (one u v e)
  rw [card_image_of_injective _ inj,card_attach] at bnd
  exact bnd

end Taper
end IUMedian
