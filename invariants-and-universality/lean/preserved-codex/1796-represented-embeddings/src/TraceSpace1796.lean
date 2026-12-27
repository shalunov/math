import RationalNames1796

/-! The coded completion is the part of the ordinary completion obtained
by taking limits along internally listed labels. The scalar field acts
on this smaller space by the limit of the listed rational operations. -/
noncomputable section
namespace IU1796
open Filter Topology IU1794.Extension UniformSpace ClarksonHost
universe u v
variable {A B : Type u} [CompleteBooleanAlgebra B] {M : Hull.{u}} {G : Generic M B}
  {F : Subfield ℝ} {D : Type v} [NormedAddCommGroup D] [NormedSpace ℚ D]

structure Presentation (G : Generic M B) (A : Type u) (D : Type v)
    [NormedAddCommGroup D] [NormedSpace ℚ D] where
  d : Trace M A → D
  onto : Function.Surjective d
  plus : Trace M A → Trace M A → Trace M A
  scale : ℚ → Trace M A → Trace M A
  add_eq : ∀ i j, d (plus i j) = d i + d j
  smul_eq : ∀ q i, d (scale q i) = q • d i
  add_code : Binary G plus
  smul_code : Action G scale
  norm_code : Lengths G (fun i => ‖d i‖)

local instance realSpace : NormedSpace ℝ (Completion D) := completionRealSpace D

@[instance_reducible] def subScalars (F : Subfield ℝ) (X : Type v)
    [NormedAddCommGroup X] [NormedSpace ℝ X] : NormedSpace F X := by
  letI : Module F X := Module.compHom X F.subtype
  exact ⟨fun r x => norm_smul_le r.val x⟩

local instance restricted : NormedSpace F (Completion D) := subScalars F _

namespace Presentation
variable (P : Presentation G A D)

def atLabel (a : Trace M A) : Completion D := P.d a

def Represents (x : Completion D) : Prop :=
  ∃ a : ℕ → Trace M A, Listed G a ∧ Tendsto (P.atLabel ∘ a) atTop (𝓝 x)

theorem add_at (a b : Trace M A) :
    P.atLabel (P.plus a b) = P.atLabel a + P.atLabel b := by
  rw [atLabel,P.add_eq,Completion.coe_add]
  rfl

theorem scale_at (q : ℚ) (a : Trace M A) :
    P.atLabel (P.scale q a) = (q : ℝ) • P.atLabel a := by
  rw [atLabel,P.smul_eq,Completion.coe_smul]
  exact (realOrbit_rat (P.atLabel a) q).symm

theorem norm_at (a : Trace M A) : ‖P.atLabel a‖ = ‖P.d a‖ := Completion.norm_coe _

end Presentation

open Presentation

theorem trace_space (A : Type u) :
    ∀ᶠ M in club, ∀ G : Generic M B, ∀ F : Subfield ℝ, (∀ x : ℝ, x ∈ F ↔ RealIn G x) →
    ∀ (D : Type v) [NormedAddCommGroup D] [NormedSpace ℚ D] (P : Presentation G A D),
    ∃ S : Submodule F (Completion D),
      (∀ x, x ∈ S ↔ P.Represents x) ∧
      (∀ x : D, (x : Completion D) ∈ S) ∧
      (∀ x : S, ‖x‖ ∈ F) := by
  filter_upwards [list_const (B := B) A,list_binary (B := B) A,list_action (B := B) A,
    list_length (B := B) A,approximates (B := B),converges (B := B)]
    with M c b a l r t G F hf D _ _ P
  have dense (x : D) : P.Represents x := by
    obtain ⟨i,rfl⟩ := P.onto x
    exact ⟨_,c G i,tendsto_const_nhds⟩
  have zero : P.Represents 0 := by simpa only [Completion.coe_zero] using dense 0
  have add (x y : Completion D) (hx : P.Represents x) (hy : P.Represents y) :
      P.Represents (x+y) := by
    obtain ⟨i,hi,ti⟩ := hx
    obtain ⟨j,hj,tj⟩ := hy
    refine ⟨_,b G _ P.add_code _ _ hi hj,?_⟩
    simpa only [Function.comp_def,add_at] using ti.add tj
  have smul (s : F) (x : Completion D) (hx : P.Represents x) : P.Represents (s • x) := by
    obtain ⟨i,hi,ti⟩ := hx
    obtain ⟨q,hq,tq⟩ := r G s.val ((hf _).mp s.property)
    refine ⟨_,a G _ P.smul_code _ _ hq hi,?_⟩
    change Tendsto _ _ (𝓝 (s.val • x))
    simpa only [Function.comp_def,scale_at] using tq.smul ti
  let S : Submodule F (Completion D) :=
    { carrier := {x | P.Represents x}
      zero_mem' := zero
      add_mem' := fun {x y} => add x y
      smul_mem' := smul }
  refine ⟨S,fun _ => Iff.rfl,dense,fun x => (hf _).mpr ?_⟩
  obtain ⟨i,hi,ti⟩ := (show P.Represents x.val from x.property)
  apply t G _ (l G _ P.norm_code i hi)
  simpa only [Function.comp_apply,norm_at,Submodule.norm_coe] using ti.norm

theorem coded_density (P : Presentation G A D) (S : Submodule F (Completion D))
    (hs : ∀ x, x ∈ S ↔ P.Represents x) (hd : ∀ x : D, (x : Completion D) ∈ S) :
    DenseRange (fun i => (⟨P.atLabel i,hd (P.d i)⟩ : S)) := by
  apply Metric.denseRange_iff.mpr
  intro x r hr
  obtain ⟨i,_,t⟩ := (hs _).mp x.property
  obtain ⟨n,hn⟩ := (Metric.tendsto_atTop.mp t) r hr
  refine ⟨i n,?_⟩
  rw [dist_comm,Subtype.dist_eq]
  exact hn _ le_rfl

end IU1796
