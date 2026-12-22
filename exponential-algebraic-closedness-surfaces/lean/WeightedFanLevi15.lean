module
public import WeightedFanHessian15
@[expose] public section
noncomputable section
open Set Filter Topology
open scoped Classical ComplexConjugate
namespace EAC.ResultI.Weighted15.Fan
variable {I V:Type*} [Fintype I] [Nonempty I] [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedSpace ℝ V] [IsScalarTower ℝ ℂ V]

def imaginary (A:I→V→L[ℂ]ℂ) (i:I):V→L[ℝ]ℝ:=Complex.imCLM.comp ((A i).restrictScalars ℝ)
@[simp] theorem imaginary_apply (A:I→V→L[ℂ]ℂ) (i:I) (v:V):imaginary A i v=(A i v).im:=rfl

def second (H:V→ℝ) (x u v:V):ℝ:=fderiv ℝ (fun y=>fderiv ℝ H y v) x u
/-- Four times the Hermitian Levi form, complex-linear in the first vector. -/
def levi4 (H:V→ℝ) (x u v:V):ℂ:=
  ((second H x u v+second H x (Complex.I • u) (Complex.I • v):ℝ):ℂ)+
    Complex.I*((second H x u (Complex.I • v)-second H x (Complex.I • u) v:ℝ):ℂ)

def edge (A:I→V→L[ℂ]ℂ) (i j:I) (v:V):ℂ:=A i v-A j v

theorem levi_pairs (A:I→V→L[ℂ]ℂ) {ε:ℝ} (ep:0<ε) (x u v:V):
    levi4 (potential (imaginary A) ε) x u v=
      ∑i,∑j,(pairWeight (imaginary A) ε x i j:ℂ)*edge A i j u*conj (edge A i j v):=by
  unfold levi4 second
  simp only [hessian_pairs _ ep,imaginary_apply,map_smul,smul_eq_mul,Complex.mul_im,Complex.I_re,Complex.I_im,zero_mul,one_mul,zero_add,Complex.ofReal_add,Complex.ofReal_sub,Complex.ofReal_sum,Finset.mul_sum]
  simp only [Finset.mul_sum,←Finset.sum_add_distrib,←Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl;intro i _;apply Finset.sum_congr rfl;intro j _
  dsimp [edge];apply Complex.ext <;> simp [Complex.mul_re,Complex.mul_im,Complex.sub_re,Complex.sub_im] <;> ring

theorem hessian_exp_strip (A:I→V→L[ℂ]ℂ) {ε:ℝ} (ep:0<ε) (x:V) (i j:I):
    pairWeight (imaginary A) ε x i j≤Real.exp (-|(edge A i j x).im|/ε)/(2*ε):=by
  let B:=imaginary A
  have im:(edge A i j x).im=B i x-B j x:=rfl
  rw [im];by_cases le:B i x≤B j x
  · rw [abs_of_nonpos (sub_nonpos.mpr le)]
    apply (pair_tail B ep x i j j (-(B i x-B j x)) (by linarith))
  · rw [abs_of_nonneg (sub_nonneg.mpr (le_of_not_ge le))]
    change weights B ε x i*weights B ε x j/(2*ε)≤_
    rw [mul_comm (weights B ε x i)]
    exact pair_tail B ep x j i i (B i x-B j x) (by linarith)

theorem near_weight (B:I→V→L[ℝ]ℝ) {ε:ℝ} (ep:0<ε) (x:V) (i:I) (c:ℝ)
    (close:∀j,B j x≤B i x+c*ε):Real.exp (-c)/(Fintype.card I:ℝ)≤weights B ε x i:=by
  have cn:0<(Fintype.card I:ℝ):=by exact_mod_cast Fintype.card_pos
  have p:=partition_pos B ε x
  have bd:partition B ε x≤(Fintype.card I:ℝ)*terms B ε x i*Real.exp c:=by
    calc _≤∑_j:I,terms B ε x i*Real.exp c:=Finset.sum_le_sum fun j _=>by
             rw [terms,terms,←Real.exp_add];apply Real.exp_le_exp.mpr;rw [div_add',div_le_div_iff_of_pos_right ep] <;>first | nlinarith [close j] | exact ep.ne'
         _=_:=by simp;ring
  unfold weights
  rw [div_le_div_iff₀ cn p,Real.exp_neg,inv_mul_eq_div,div_le_iff₀ (Real.exp_pos c)]
  simpa [mul_comm,mul_left_comm,mul_assoc] using bd

theorem near_pair (B:I→V→L[ℝ]ℝ) {ε:ℝ} (ep:0<ε) (x:V) (i j:I) (c:ℝ)
    (a:∀k,B k x≤B i x+c*ε) (b:∀k,B k x≤B j x+c*ε):
    (Real.exp (-c)/(Fintype.card I:ℝ))^2/(2*ε)≤pairWeight B ε x i j:=by
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [sq];apply mul_le_mul (near_weight B ep x i c a) (near_weight B ep x j c b) (by positivity) (weights_pos ..).le
end EAC.ResultI.Weighted15.Fan
end
