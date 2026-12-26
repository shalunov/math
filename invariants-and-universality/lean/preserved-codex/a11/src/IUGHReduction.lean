import IUGHAssemble
import IUGHGraphCode
import IUChoiceNice

/-! The reduction on one fixed carrier. The coordinate equivalence
is a parameter chosen once. Its second coordinate belongs to the
original forest, with no uniform bound on the degrees required. -/
namespace IUA11
open Set MeasureTheory GH
set_option synthInstance.maxSize 4096

variable {T X Y : Type} [MeasurableSpace X] [StandardBorelSpace X]
  [MeasurableSpace Y] [StandardBorelSpace Y] [MeasurableSpace T]

structure Reduction (G : SimpleGraph X) (A : Set T) (e : Y ≃ᵐ Par × X)
    (C : T → Set (Par × X)) (f : T → Code) : Prop where
  joint : MeasurableSet {p : T × Par × X | p.2 ∈ C p.1}
  identity : ∀ t, graph Y (f t) = fibers G e (C t)
  codes : Measurable f
  valid : ∀ t, Good Y (f t)
  adjacency : MeasurableSet {p : T × Y × Y | (graph Y (f p.1)).Adj p.2.1 p.2.2}
  hyperfinite : ∀ t, ∃ K : Exhaust (graph Y (f t)), Borels (graph Y (f t)) K
  forest : ∀ t, (graph Y (f t)).IsAcyclic
  locallyFinite : ∀ t, Nonempty (graph Y (f t)).LocallyFinite
  degree : ∀ k : ℕ, (∀ v, (G.neighborSet v).ncard ≤ k) →
    ∀ t v, ((graph Y (f t)).neighborSet v).ncard ≤ k
  positive : ∀ t ∈ A, Dim (graph Y (f t)) 1
  negative : ∀ t ∉ A, ¬ ∃ d, Dim (graph Y (f t)) d

variable {G : SimpleGraph X} {A : Set T}

namespace Reduction
variable {e : Y ≃ᵐ Par × X} {C : T → Set (Par × X)} {f : T → Code}
  (h : Reduction G A e C f)
include h
omit [StandardBorelSpace X]

theorem dim_iff (t : T) : t ∈ A ↔ ∃ d, Dim (graph Y (f t)) d :=
  ⟨fun a => ⟨1,h.positive t a⟩, fun hd => by_contra fun a => h.negative t a hd⟩

theorem dichotomy (t : T) : Dim (graph Y (f t)) 1 ∨ ¬ ∃ d, Dim (graph Y (f t)) d :=
  (em (t ∈ A)).imp (h.positive t) (h.negative t)

theorem target_iff {k : ℕ} (hk : ∀ v, (G.neighborSet v).ncard ≤ k) (t : T) :
    t ∈ A ↔ f t ∈ Target Y :=
  ⟨fun a => ⟨h.valid t,h.locallyFinite t,⟨k,h.degree k hk t⟩,(h.dim_iff t).mp a⟩,
    fun b => (h.dim_iff t).mpr b.2.2.2⟩

end Reduction

variable [G.LocallyFinite] {K : Exhaust G} [TopologicalSpace T] [PolishSpace T] [BorelSpace T]

theorem forest_reduction_on (h : Borels G K) (acyc : G.IsAcyclic)
    (bad : ¬ ∃ d, Dim G d) (hA : Sigma12 A) (e : Y ≃ᵐ Par × X) :
    ∃ C f, Reduction G A e C f := by
  have empty : Phi G univ = ∅ := Set.eq_empty_iff_forall_notMem.mpr
    fun _ hc => bad ⟨1,forestDim h.adj acyc (phi_full hc)⟩
  obtain ⟨a,ha,c,hc,hgood⟩ := profile_codes G K h
  obtain ⟨B,mb,red⟩ := Choice.hard (Phi G) empty a ha c hc hgood (phi_analytic h.adj) hA
  let C (t : T) := {p : Par × X | p.2 ∈ B t p.1}
  have mc : MeasurableSet {p : T × Par × X | p.2 ∈ C p.1} := mb
  have sect (t : T) : MeasurableSet (C t) :=
    mc.preimage (measurable_const (a := t) |>.prodMk measurable_id)
  have ma : MeasurableSet {p : T × Y × Y | (fibers G e (C p.1)).Adj p.2.1 p.2.2} := by
    have m₁ : Measurable (fun p : T × Y × Y => e p.2.1) := e.measurable.comp measurable_snd.fst
    have m₂ : Measurable (fun p : T × Y × Y => e p.2.2) := e.measurable.comp measurable_snd.snd
    exact (measurableSet_eq_fun m₁.fst m₂.fst).inter
      ((mc.preimage (measurable_fst.prodMk m₁)).inter
      ((mc.preimage (measurable_fst.prodMk m₂)).inter (h.adj.preimage (m₁.snd.prodMk m₂.snd))))
  obtain ⟨f,mf,vf,hf⟩ := sectionCodes ma
  have read_eq (t : T) (x y : Y) :
      (x,y) ∈ read (Y × Y) (f t) ↔ (fibers G e (C t)).Adj x y := hf t (x,y)
  have eq (t : T) : graph Y (f t) = fibers G e (C t) := by
    ext x y
    exact ⟨fun h => (read_eq t x y).mp h.2.1,
      fun h => ⟨h.ne,(read_eq t x y).mpr h,(read_eq t y x).mpr h.symm⟩⟩
  refine ⟨C,f,mc,eq,mf,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro t
    exact ⟨vf t,fun x y => by rw [eq]; exact read_eq t x y⟩
  · simp_rw [eq]
    exact ma
  · intro t
    rw [eq]
    exact fibers_hyperfinite h e (sect t)
  · intro t
    rw [eq]
    exact fibers_acyclic acyc e (C t)
  · intro t
    rw [eq]
    exact ⟨inferInstance⟩
  · intro k hk t
    rw [eq]
    exact fibers_degree e (C t) k hk
  · intro t ht
    rw [eq]
    exact (selector_dim h.adj acyc e (sect t)).1 ((red t).mp ht)
  intro t ht
  rw [eq]
  exact fun hd => ht ((red t).mpr ((selector_dim h.adj acyc e (sect t)).2 hd))

theorem fixed_forest_reduction (h : Borels G K) (acyc : G.IsAcyclic)
    (bad : ¬ ∃ d, Dim G d) (hA : Sigma12 A) :
    ∃ (e : X ≃ᵐ Par × X), ∃ C f, Reduction G A e C f :=
  ⟨_,forest_reduction_on h acyc bad hA
    (PolishSpace.measurableEquivOfNotCountable (forest_large acyc bad)
      (forest_product_large acyc bad))⟩

end IUA11
