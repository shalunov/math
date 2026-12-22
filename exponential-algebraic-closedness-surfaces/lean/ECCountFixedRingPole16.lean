module
public import ECCountZeroStageDepth16
@[expose] public section
noncomputable section
open Set Filter Topology Polynomial Metric MeasureTheory
open scoped Classical
namespace EAC.ResultI.Weighted15.Block16
open Normal14 Return14 Phase15 StrictCone Freeze15
variable {n:ℕ}{V:Set (Point n)}
def RingPole (O:Set (Vec 3))(f:Vec 3→ℂ):Prop:=
  ∃m:ℕ,∃C>0,∀z∈O,z 0≠0→‖z 0‖≤1→‖z 0‖^m*‖f z‖≤C
namespace RingPole
variable {O:Set (Vec 3)} {f g:Vec 3→ℂ}
theorem const (c:ℂ):RingPole O (fun _=>c):=by
  exact ⟨0,‖c‖+1,by positivity,by intros;simp⟩
theorem add (F:RingPole O f)(G:RingPole O g):RingPole O (fun z=>f z+g z):=by
  obtain ⟨a,C,Cp,A⟩:=F;obtain ⟨b,D,Dp,B⟩:=G
  refine ⟨a+b,C+D,add_pos Cp Dp,?_⟩;intro z hz nt ts
  have za:‖z 0‖^(a+b)≤‖z 0‖^a:=pow_le_pow_of_le_one (norm_nonneg _) ts (Nat.le_add_right ..)
  have zb:‖z 0‖^(a+b)≤‖z 0‖^b:=pow_le_pow_of_le_one (norm_nonneg _) ts (Nat.le_add_left ..)
  calc
    _≤‖z 0‖^(a+b)*(‖f z‖+‖g z‖):=by gcongr;exact norm_add_le .. 
    _≤C+D:=by rw [mul_add];exact add_le_add ((mul_le_mul_of_nonneg_right za (norm_nonneg _)).trans (A z hz nt ts)) ((mul_le_mul_of_nonneg_right zb (norm_nonneg _)).trans (B z hz nt ts))
theorem mul (F:RingPole O f)(G:RingPole O g):RingPole O (fun z=>f z*g z):=by
  obtain ⟨a,C,Cp,A⟩:=F;obtain ⟨b,D,Dp,B⟩:=G
  refine ⟨a+b,C*D,mul_pos Cp Dp,?_⟩;intro z hz nt ts
  calc
    _=(‖z 0‖^a*‖f z‖)*(‖z 0‖^b*‖g z‖):=by rw [pow_add,norm_mul];ring
    _≤_:=mul_le_mul (A _ hz nt ts) (B _ hz nt ts) (by positivity) Cp.le
theorem poly {σ:Type*}(Y:Vec 3→σ→ℂ)(F:∀i,RingPole O (fun z=>Y z i))(p:MvPolynomial σ ℂ):RingPole O (fun z=>MvPolynomial.eval (Y z) p):=by
  induction p using MvPolynomial.induction_on with
  | C c=>simpa using (const (O:=O) c)
  | add p q hp hq=>simpa using hp.add hq
  | mul_X p j hp=>simpa using hp.mul (F j)
theorem clock (w:WeightedContact V)(F:∀i,RingPole O (fun z=>jointPhysical w z i))(p:Polynomial (CoordRing (addClosure V))):
    RingPole O (fun z:Vec 3=>clockRead _ p (z 0) (jointPhysical w z)):=by
  have ti(i:ℕ):RingPole O (fun z=>(z 0)^i):=⟨0,1,zero_lt_one,by intro z hz nt ts;simp only [pow_zero,one_mul,norm_pow];exact pow_le_one₀ (norm_nonneg _) ts⟩
  have ci(i):RingPole O (fun z=>viewPoly _ (p.coeff i) (jointPhysical w z)*(z 0)^i):=(poly _ F (repPoly _ (p.coeff i))).mul (ti i)
  have sum(s:Finset ℕ):RingPole O (fun z=>∑i∈s,viewPoly _ (p.coeff i) (jointPhysical w z)*(z 0)^i):=by
    induction s using Finset.induction_on with
    | empty=>simpa using (const (O:=O) 0)
    | insert a s ha ih=>simpa only [Finset.sum_insert ha] using (ci a).add ih
  exact sum p.support
end RingPole
end EAC.ResultI.Weighted15.Block16
end
