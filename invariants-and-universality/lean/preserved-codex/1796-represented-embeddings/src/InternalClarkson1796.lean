import TraceSpace1796

/-! The midpoint law is evaluated in the ordered field of cut representatives.
In particular the exponent ranges over that field and need not be a ground
parameter of the hull. The ambient completion lemma is the frozen one. -/
noncomputable section
namespace IU1796
open Filter Topology IU1794.Extension UniformSpace ClarksonHost
universe u v
variable {A B : Type u} [CompleteBooleanAlgebra B] {M : Hull.{u}} {G : Generic M B}
  {F : Subfield ℝ} {D : Type v} [NormedAddCommGroup D] [NormedSpace ℚ D]

attribute [local instance] realSpace restricted

def internalNorm {X : Type v} [NormedAddCommGroup X] (hn : ∀ x : X, ‖x‖ ∈ F) (x : X) : F :=
  ⟨‖x‖,hn x⟩

def Law (hf : ∀ x : ℝ, x ∈ F ↔ RealIn G x) (pow : PowClosed G)
    {X : Type v} [NormedAddCommGroup X] [NormedSpace F X] (hn : ∀ x : X, ‖x‖ ∈ F)
    (p : F) (pos : 0 < p) : Prop :=
  ∀ x y : X,
    expPower hf pow (internalNorm hn ((1 / 2 : F) • (x+y))) p pos +
    expPower hf pow (internalNorm hn ((1 / 2 : F) • (x-y))) p pos ≤
    (expPower hf pow (internalNorm hn x) p pos +
      expPower hf pow (internalNorm hn y) p pos) / 2

lemma two_coe (F : Subfield ℝ) : (2 : F).val = (2 : ℝ) := by
  change F.subtype 2 = _
  exact map_ofNat F.subtype 2

lemma pos_of_two {p : F} (hp : 2 < p) : 0 < p := by
  change (2 : F).val < p.val at hp
  rw [two_coe] at hp
  exact (show (0 : ℝ) < 2 by norm_num).trans hp

theorem half_eq (S : Submodule F (Completion D)) (x : S) :
    ‖(1 / 2 : F) • x‖ = ‖(1 / 2 : ℚ) • x.val‖ := by
  rw [← Submodule.norm_coe,Submodule.coe_smul]
  change ‖(1 / 2 : F).val • x.val‖ = _
  rw [Subfield.coe_div,Subfield.coe_one,two_coe]
  have e : (1 / 2 : ℝ) • x.val = (1 / 2 : ℚ) • x.val := by
    have g : ((1 / 2 : ℚ) : ℝ) • x.val = (1 / 2 : ℚ) • x.val :=
      realOrbit_rat x.val (1 / 2)
    simpa only [Rat.cast_div,Rat.cast_one,Rat.cast_ofNat] using g
  rw [e]

local instance codedSpace (S : Submodule F (Completion D)) : NormedSpace F S where
  norm_smul_le r x := norm_smul_le r.val x.val

theorem law_iff (hf : ∀ x : ℝ, x ∈ F ↔ RealIn G x) (pw : PowClosed G)
    (S : Submodule F (Completion D)) (hd : ∀ x : D, (x : Completion D) ∈ S)
    (hn : ∀ x : S, ‖x‖ ∈ F) (p : F) (hp : 2 < p) :
    Law hf pw hn p (pos_of_two hp) ↔ Clarkson p.val D := by
  have h2 : (2 : ℝ) < p.val := (two_coe F).symm.trans_lt hp
  have e : Law hf pw hn p (pos_of_two hp) ↔
      ∀ x y : S, ‖(1 / 2 : ℚ) • (x.val+y.val)‖ ^ p.val +
        ‖(1 / 2 : ℚ) • (x.val-y.val)‖ ^ p.val ≤ (‖x.val‖ ^ p.val + ‖y.val‖ ^ p.val) / 2 := by
    unfold Law
    refine forall_congr' fun x => forall_congr' fun y => ?_
    change ((_ + _ : F).val ≤ ((_ + _ : F) / 2).val) ↔ _
    rw [Subfield.coe_div,two_coe,Subfield.coe_add,Subfield.coe_add]
    simp only [expPower,internalNorm,half_eq,Submodule.coe_add,Submodule.coe_sub,Submodule.norm_coe]
  rw [e]
  constructor
  · intro h x y
    have g := h ⟨_,hd x⟩ ⟨_,hd y⟩
    simpa only [← Completion.coe_add,← Completion.coe_sub,← Completion.coe_smul,
      Completion.norm_coe] using g
  · intro h x y
    exact clarkson_completion h2 h x.val y.val

/-- Each internal linear embedding gives an additive topological embedding
on these very carriers. -/
theorem additive_of_internal {X Y : Type v} [NormedAddCommGroup X] [NormedSpace F X]
    [NormedAddCommGroup Y] [NormedSpace F Y] (S : Submodule F Y) (e : X ≃L[F] S) :
    ∃ f : X →+ Y, IsEmbedding f ∧ ∀ r : F, ∀ x, f (r • x) = r • f x := by
  let f : X →ₗ[F] Y := S.subtype.comp e.toLinearEquiv.toLinearMap
  exact ⟨f.toAddMonoidHom,(IsEmbedding.subtypeVal (p := fun y : Y => y ∈ S)).comp e.toHomeomorph.isEmbedding,
    fun r x => f.map_smul r x⟩

end IU1796
