module
public import StrictFirstPrintedGerm16
@[expose] public section
noncomputable section
set_option maxHeartbeats 300000
open Set Filter Topology Algebra Polynomial Metric Real
open scoped Classical
namespace EAC.ResultI.Weighted15.Block16
open Phase15 Count.HP.Path.Relative Count.HP.Path.Relative.Slab Return14 Normal14 StrictCone StrictCone.Freeze15 Leaf16 Leaf16.Clock Leaf16.First Leaf16.Spread Wronskian16 Divisor16
variable {K:Type}[Field K][Algebra ℂ K]{k n:ℕ}{q:(Point n→ℂ)→ₐ[ℂ]K}{V:Set (Point n)}(w:WeightedContact V)(c:ℂ)(z:Vec 3)(A:Rows k n)
def regTerm (f:LaurentOver (baseRing q (noneRows n)) k)(r:Row k):Ring w:=Polynomial.C (asBase V (f.coeff r))
def resTerm [(coordIdeal (addClosure V)).IsPrime](P:LaurentRing (Jfield V) k)(r:Row k):Ring w:=
  (Qread w (P.coeff r)).num *∏b∈P.coeff.support.erase r,(Qread w (P.coeff b)).den
def expBank (S:Finset (Row k))(p:Row k→Ring w)(s:ℂ):ℂ:=∑r∈S,atom w c z (p r) s*Complex.exp (First.phase w c z A r s)
theorem print_bank (f:LaurentOver (baseRing q (noneRows n)) k)(s:ℂ)
    (hx:jointPhysical w (First.line c z s)∈addClosure V):
    onLine w c z A f s=expBank w c z A f.coeff.support (regTerm w f) s:=by
  let x:=jointPhysical w (First.line c z s)
  unfold onLine physicalCut expBank;apply Finset.sum_congr rfl;intro i _
  have e:atom w c z (regTerm w f i) s=MvPolynomial.eval (EAC.joint (noneRows n) (graph x)) (slotPoly (noneRows n) (f.coeff i)):=by
    unfold atom;rw [clockRead_at _ _ _ _ hx];exact (pointTime_C _ _ hx _ _).trans (base_coeff_physical hx _)
  rw [e,phase_row];congr 1
  change chi i (monMap A (expo x))=Complex.exp (lin i (addMap A x))
  rw [show monMap A (expo x)=expo (addMap A x) from congrArg Prod.snd (graph_map A x),chi_expo]
theorem residual_bank [(coordIdeal (addClosure V)).IsPrime](P:LaurentRing (Jfield V) k)(s:ℂ)
    (hx:jointPhysical w (First.line c z s)∈addClosure V):
    clearedLine w c z A P s=expBank w c z A P.coeff.support (resTerm w P) s:=by
  unfold clearedLine cleared expBank;apply Finset.sum_congr rfl;intro i _;congr 1
  unfold atom resTerm
  simp only [clockRead_at _ _ _ _ hx,map_mul,map_prod]
theorem expBank_upper {R:ℝ}(v:Fin 2→ℝ)(c:ℂ)
    (bd:∀p:Ring w,∃K>0,∀z∈ball (Freeze15.center v) R,z 0≠0→‖z 0‖≤1→‖atom w c z p 0‖≤exp (K*lineLog z))
    (S:Finset (Row k))(p:Row k→Ring w):
    ∀ε>0,∀ᶠt:ℂ in 𝓝[≠]0,∀z∈ball (Freeze15.center v) R,z 0=t→∀H:ℝ,(∀i∈S,(First.phase w c z A i 0).re≤H)→
      ‖expBank w c z A S p 0‖≤exp (H+ε*lineScale w.a t):=by
  classical
  choose kf kp kb using bd;let M:=∑i∈S,kf (p i)
  let N:ℝ:=S.card
  have nn:0≤N:=Nat.cast_nonneg _
  have ks(i)(ih:i∈S):kf (p i)≤M:=Finset.single_le_sum (fun j _=>(kp (p j)).le) ih
  intro ε ep;obtain ⟨top,_,budget⟩:=time_separation w.pos ((M+N)/ε)
  filter_upwards [budget,top.eventually (eventually_ge_atTop 1)] with t pay one
  intro z hz et H hi
  have nz:z 0≠0:=et ▸ pay.1;have sm:‖z 0‖≤1:=et ▸ pay.2.1
  have eq:lineLog z=depth t:=by unfold lineLog depth;rw [et]
  have each(i)(hm:i∈S):‖atom w c z (p i) 0*Complex.exp (First.phase w c z A i 0)‖≤exp (M*depth t+H):=by
    rw [norm_mul,Complex.norm_exp,exp_add];apply mul_le_mul _ (exp_le_exp.mpr (hi i hm)) (exp_pos _).le (exp_pos _).le
    apply (kb _ _ hz nz sm).trans;rw [eq];exact exp_le_exp.mpr (mul_le_mul_of_nonneg_right (ks i hm) (zero_le_one.trans one))
  apply (norm_sum_le ..).trans ((Finset.sum_le_sum each).trans ?_);rw [Finset.sum_const,nsmul_eq_mul]
  have cs:=EACJensen16.constant_cost N (depth t) nn one
  apply (mul_le_mul_of_nonneg_right cs (exp_pos _).le).trans;rw [←exp_add];apply exp_le_exp.mpr
  have pay':=mul_le_mul_of_nonneg_right pay.2.2 ep.le
  rw [show (M+N)/ε*depth t*ε=(M+N)*depth t by field_simp] at pay';linarith
end EAC.ResultI.Weighted15.Block16
end
