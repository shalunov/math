module
public import WeightedOldGrowth16
public import WeightedPhysicalOldArc16
@[expose] public section
noncomputable section
set_option maxHeartbeats 1200000
open Set Filter Topology Matrix Real
open scoped Classical
namespace EACJensen16.OldGrowth
open EAC EAC.ResultI EAC.ResultI.Count EAC.ResultI.Count.HP EAC.ResultI.Phase15 EAC.ResultI.StrictCone EAC.ResultI.StrictCone.Freeze15 EAC.ResultI.Weighted15.Leaf16
variable {n k:ℕ}{V:Set (Point n)}
theorem power_le_exp {X:ℝ}(one:1≤X){a:ℕ}(pos:0<a)(b:ℕ):
    X^b≤exp ((b:ℝ)*X^a):=by
  have xp:0<X:=zero_lt_one.trans_le one
  have lt:log X≤X^a:=(log_le_self xp.le).trans (by simpa using pow_le_pow_right₀ one pos)
  rw [←exp_log xp,←exp_nat_mul];rw [exp_log xp]
  exact exp_le_exp.mpr (mul_le_mul_of_nonneg_left lt (Nat.cast_nonneg b))
def reading (w:WeightedContact V)(p:ℂ×Vec 2):Vec n:=restored w p.1 p.2
theorem row_moderate (w:WeightedContact V)(v:Vec 2)(vo:v∈w.O)(b:Row n):
    Moderate (physicalFilter v) (scale w.a) (fun p=>lin b (reading w p)):=by
  let B:Rows 1 n:=fun _=>b
  obtain ⟨C,cp,bound⟩:=Raw16.size_of_rows w B w.b (fun _ j _=>by unfold scaleWeights;split <;> first | exact w.gap.le | rfl) v vo
  let l:=physicalFilter v
  have big:=clock_basics (⊤:Filter Unit) (fun _=>1) (Eventually.of_forall fun _=>le_rfl) v w.a
  obtain ⟨K,kp,h⟩:=const (physicalFilter v) (scale w.a) (big.mono fun _ h=>h.2.2) (C:ℂ)
  refine ⟨K+w.b,by positivity,?_⟩
  filter_upwards [bound.filter_mono nhdsWithin_le_nhds,big,h] with p bd h₀ hc
  have bound:=bd h₀.1 h₀.2.1 (0:Fin 1)
  have one:1≤‖p.1‖⁻¹:=(one_le_inv₀ (norm_pos_iff.mpr h₀.1)).mpr h₀.2.1
  have powb:=power_le_exp one w.pos w.b
  simp only [inv_pow] at powb
  have kc:C≤exp (K*scale w.a p):=by simpa [Complex.norm_real,Real.norm_eq_abs,abs_of_pos cp] using hc
  exact bound.trans (by rw [add_mul,exp_add]; exact mul_le_mul kc powb (by positivity) (exp_pos _).le)
theorem row_exp_bound (w:WeightedContact V)(v:Vec 2)(vo:v∈w.O)(A:Rows k n)
    (ord:∀i j,(A*w.H) i j≠0→scaleWeights w j≤w.a)(b:Row k):
    Moderate (physicalFilter v) (scale w.a) (fun p=>Complex.exp (lin (rowProd b A) (reading w p))):=by
  let B:Rows 1 k:=fun _=>b
  have good(i:Fin 1)(j:Fin n)(h:((B*A)*w.H) i j≠0):scaleWeights w j≤w.a:=by
    by_contra c
    apply h;rw [Matrix.mul_assoc,Matrix.mul_apply];apply Finset.sum_eq_zero;intro t _
    have z:(A*w.H) t j=0:=by by_contra ne;exact c (ord t j ne)
    rw [z,mul_zero]
  obtain ⟨C,cp,bound⟩:=Raw16.size_of_rows w (B*A) w.a good v vo
  refine ⟨C,cp.le,?_⟩
  filter_upwards [bound.filter_mono nhdsWithin_le_nhds,clock_basics (⊤:Filter Unit) (fun _=>1) (Eventually.of_forall fun _=>le_rfl) v w.a] with p hr h
  rw [Complex.norm_exp];apply exp_le_exp.mpr
  apply (Complex.re_le_norm _).trans;exact hr h.1 h.2.1 (0:Fin 1)
theorem actual_slot (w:WeightedContact V)(v:Vec 2)(vo:v∈w.O)(A:Rows k n)
    (ord:∀i j,(A*w.H) i j≠0→scaleWeights w j≤w.a)(i:Slots n k):
    Moderate (physicalFilter v) (scale w.a) (fun p=>signals (EAC.graph (reading w p)) (labels A i)):=by
  rcases i with (i|j)|(b|b)
  · have h:=row_moderate w v vo (fun j=>if i=j then 1 else 0)
    simpa [lin,signals,labels,coords,EAC.ResultI.raw,EAC.graph] using h
  · change Moderate _ _ (fun p=>chi (A j) (expo (reading w p)))
    simp_rw [chi_expo]
    have e:rowProd (fun l=>if j=l then 1 else 0) A=A j:=by ext s;simp [rowProd,Finset.sum_ite_eq]
    rw [←e];exact row_exp_bound w v vo A ord _
  · exact row_moderate w v vo b
  · change Moderate _ _ (fun p=>chi (rowProd b A) (expo (reading w p)))
    simp_rw [chi_expo];exact row_exp_bound w v vo A ord b
end EACJensen16.OldGrowth
end
