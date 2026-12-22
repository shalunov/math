module
public import WeightedFoldedJet15
@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory MvPolynomial
open scoped Classical ComplexConjugate
namespace EAC.ResultI.Weighted15.Fan
open StrictCone (axis)
variable {n:ℕ} {I J:Type*} [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]
def foldedTrace (S:Set (Vec n)) (π:Vec n→Vec 2) (f:Vec (n+1)→ℂ)
    (A:I→Vec n→L[ℂ]ℂ) (B:J→Vec n→L[ℂ]ℂ) (a:I→ℝ) (b:J→ℝ) (ε δ:ℝ) (v:Vec 2):ℂ:=
  frameTrace S π (fun g w=>∫t:ℂ,f (timePair t (g w))*(tValue A a B b ε δ (g w) (fderiv ℂ g w (axis 0)) (fderiv ℂ g w (axis 1)) t:ℂ)) v

theorem folded_trace {S:Set (Vec n)} (pr:ClosedPrime S) (up:¬AtLeast S id 3) (π:Vec n→Vec 2)
    (A:I→Vec n→L[ℂ]ℂ) (B:J→Vec n→L[ℂ]ℂ) (a:I→ℝ) (b:J→ℝ) {ε δ:ℝ} (ep:0<ε) (dp:0<δ)
    (f:Vec (n+1)→ℂ) (fc:Continuous f) (fk:HasCompactSupport f):
    let r:=fun _:Fin 1=>(X 0:Normal14.BP (n+1))
    Integrable (foldedTrace S π f A B a b ε δ) volume ∧
      (16:ℂ)*leviAction (cylinder S) (cylProjection π) r r f (wall (displace A a) ε) (wall (displace B b) δ)=
       ∫v,foldedTrace S π f A B a b ε δ v:=by
  intro r
  let P:=displace A a;let Q:=displace B b
  let E:=fun (s:J×J×I×I)=>edgePolys A B s.2.2.1 s.2.2.2 s.1 s.2.1
  let F:=fun (s:J×J×I×I) y=>f y*mixedWeight P Q ε δ y s.2.2.1 s.2.2.2 s.1 s.2.1
  let T:=fun (s:J×J×I×I)=>frameTrace S π (coeffForm (timeFold (F s)) (E s) (E s))
  have cc (s):Continuous (F s):=fc.mul (((pairWeight_smooth P ε _ _).continuous.mul (pairWeight_smooth Q δ _ _).continuous).div_const _)
  have kk (s):HasCompactSupport (F s):=fk.mul_right
  have it (s:J×J×I×I):Integrable (T s) volume:=coeffForm_integrable S pr up π _ _ _ (timeFold_regular (cc s) (kk s)).1 (timeFold_regular (cc s) (kk s)).2
  have eq:foldedTrace S π f A B a b ε δ=fun v=>(16:ℂ)*∑s:J×J×I×I,T s v:=by
    funext v;by_cases h:Nonempty (FiberFrame S π v)
    · simp only [foldedTrace,T,frameTrace,dif_pos h];rw [Finset.sum_comm,Finset.mul_sum]
      apply Finset.sum_congr rfl;intro k _
      simpa only [Fintype.sum_prod_type,F,E] using (folded_density A B a b ep dp f fc fk _ v ((Classical.choice h).good.self_of_nhds.1 k)).symm
    · simp [foldedTrace,T,frameTrace,h]
  rw [eq];constructor
  · exact (integrable_finsetSum _ (fun s _=>it s)).const_mul _
  · rw [integral_const_mul,integral_finsetSum _ (fun s _=>it s),mixed_action _ (cylinder_prime pr) (cylinder_dim_upper up) _ r r f fc fk P Q ep dp]
    congr 1;simp only [Fintype.sum_prod_type];apply Finset.sum_congr rfl;intro k _;apply Finset.sum_congr rfl;intro l _
    apply Finset.sum_congr rfl;intro i _;apply Finset.sum_congr rfl;intro j _
    exact mixed_time_term pr up π A B a b i j k l (F (k,l,i,j)) (cc _) (kk _)

end EAC.ResultI.Weighted15.Fan
end
