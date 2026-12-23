module
public import SuccessiveRootsPresentationsExact
public import Mathlib.SetTheory.Cardinal.Continuum

@[expose] public section
universe u
namespace InvariantsUniversality.SuccessiveRoots
open scoped Classical BigOperators
open InvariantsUniversality.Coordinates InvariantsUniversality.LevelDivision
noncomputable section

theorem assemble_map {I E V : Type*} [AddCommGroup E] [AddCommGroup V] (p : E →+ V)
    (x : I → E) (a : Coeffs I) : p (assemble x a) = assemble (fun i => p (x i)) a := by
  induction a using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => rw [map_add,map_add,map_add,ha,hb]
  | single i z => rw [assemble_single,assemble_single,map_zsmul]

theorem assemble_repr {I V : Type*} [AddCommGroup V] [Module ℚ V] (B : Module.Basis I ℚ V)
    (r : ℚ) (a : Coeffs I) :
    B.repr (assemble (fun i => r • B i) a) = r • rationalCoeffs a := by
  induction a using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => rw [map_add,map_add,map_add,smul_add,ha,hb]
  | single i z =>
    rw [assemble_single,map_zsmul,LinearEquiv.map_smul,B.repr_self,rationalCoeffs,
      Finsupp.mapRange.addMonoidHom_apply,Finsupp.mapRange_single]
    rw [smul_comm z r,Finsupp.smul_single,Finsupp.smul_single]
    norm_num

theorem cantorLex_card : Cardinal.mk CantorLex = Cardinal.continuum := by
  change Cardinal.mk (ℕ → Bool) = Cardinal.continuum
  rw [Cardinal.mk_arrow,Cardinal.mk_nat,Cardinal.mk_bool,Cardinal.continuum,Cardinal.lift_id,Cardinal.lift_aleph0]

theorem rationalExact_to_H {S V : Type} [AddCommGroup S] [AddCommGroup V] [Module ℚ V]
    (X : RationalExact S V) (hc : Cardinal.mk V ≤ Cardinal.continuum) :
    let := X.group
    ∃ f : X.E →+ H S, ∀ x : S, f (X.base x) = baseEmbed S x := by
  let := X.group
  let I := Module.Basis.ofVectorSpaceIndex ℚ V
  let B : Module.Basis I ℚ V := Module.Basis.ofVectorSpace ℚ V
  have hs : Cardinal.mk I ≤ Cardinal.mk CantorLex := by
    rw [cantorLex_card]
    exact (Cardinal.mk_le_of_injective B.injective).trans hc
  obtain ⟨tag⟩ := (Cardinal.le_def _ _).mp hs
  let g (n : ℕ) (i : I) : X.E := (X.surject (fracScale n • B i)).choose
  have hg (n : ℕ) (i : I) : X.onto (g n i) = fracScale n • B i :=
    (X.surject _).choose_spec
  have defect_mem (n : ℕ) (i : I) : g n i - (n+2) • g (n+1) i ∈ X.base.range := by
    rw [← X.exactness,AddMonoidHom.mem_ker,map_sub,map_nsmul,hg,hg,← smul_assoc,sub_eq_zero,fracScale_recurrence n]
  let d (n : ℕ) (i : I) : S := (defect_mem n i).choose
  have hd (n : ℕ) (i : I) : g n i = X.base (d n i) + (n+2) • g (n+1) i :=
    (eq_add_of_sub_eq (defect_mem n i).choose_spec.symm)
  let y (i : I) : Labels S := (fun n => d n i,tag i)
  have hY (n : ℕ) (i : I) : rootLetter S n (y i) =
      baseEmbed S (d n i) + (n+2) • rootLetter S (n+1) (y i) := rootLetter_transition n (y i)
  have coeffMap (n : ℕ) (a : PresentationStage S I) :
      B.repr (X.onto (presentationMap X.base (g n) a)) = fracScale n • rationalCoeffs a.2 := by
    rw [presentationMap_apply,map_add,show X.onto (X.base a.1)=0 from by
      rw [← AddMonoidHom.mem_ker,X.exactness]; exact ⟨a.1,rfl⟩,zero_add,assemble_map]
    simp_rw [hg]
    exact assemble_repr B _ _
  have inj (n : ℕ) : Function.Injective (presentationMap X.base (g n)) := by
    intro a b h
    have hq := congrArg (fun x => B.repr (X.onto x)) h
    rw [coeffMap,coeffMap] at hq
    have hq' := congrArg (fun x : I →₀ ℚ => (fracScale n)⁻¹ • x) hq
    simp only [smul_smul, inv_mul_cancel₀ (fracScale_nonzero n),one_smul] at hq'
    have e := rationalCoeffs_injective hq'
    rw [presentationMap_apply,presentationMap_apply,e] at h
    exact Prod.ext (X.inject (add_right_cancel h)) e
  have exhaust (x : X.E) : ∃ (n : ℕ) (a : PresentationStage S I),
      presentationMap X.base (g n) a = x := by
    obtain ⟨n,b,hb⟩ := rationalCoeffs_cleared (B.repr (X.onto x))
    have e : X.onto (assemble (g n) b) = X.onto x := by
      apply B.repr.injective
      rw [assemble_map]
      simp_rw [hg]
      exact (assemble_repr B _ _).trans hb
    have hm : x-assemble (g n) b ∈ X.base.range := by
      rw [← X.exactness,AddMonoidHom.mem_ker,map_sub,e,sub_self]
    obtain ⟨a,ha⟩ := hm
    exact ⟨n,(a,b),by rw [presentationMap_apply,ha,sub_add_cancel]⟩
  exact presentations_transfer X.base (baseEmbed S) g (fun n i => rootLetter S n (y i)) d hd hY inj exhaust

theorem successive_roots_extend_hom {S A : Type} [AddCommGroup S] [AddCommGroup A]
    (hS : ∀ t : S, ∃ m : ℕ, 0 < m ∧ m • t = 0) (hA : Cardinal.mk A ≤ Cardinal.continuum)
    (g : torsionPart A →+ S) :
    ∃ f : A →+ H S, ∀ a : torsionPart A, f a.val = baseEmbed S (g a) := by
  obtain ⟨X,ff,hf⟩ := rational_extension hS g
  let := X.group
  have hc : Cardinal.mk (QEnvelope A) ≤ Cardinal.continuum :=
    (rationalEnvelope_size A).trans (max_le hA Cardinal.aleph0_le_continuum)
  obtain ⟨t,ht⟩ := rationalExact_to_H X hc
  exact ⟨t.comp ff,fun a => by rw [AddMonoidHom.comp_apply,hf,ht]⟩

end
end InvariantsUniversality.SuccessiveRoots
#print axioms InvariantsUniversality.SuccessiveRoots.successive_roots_extend_hom
