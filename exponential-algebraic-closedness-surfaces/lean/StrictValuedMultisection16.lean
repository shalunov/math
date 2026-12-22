module
public import StrictPolynomialMultisection16
@[expose] public section
noncomputable section
open Set Algebra Filter Topology
namespace EAC.ResultI.Phase15
open Return14
variable {R S:Type} [CommRing R] [IsDomain R] [Algebra ℂ R]
    [CommRing S] [IsDomain S] [Algebra ℂ S] [Algebra R S] [IsScalarTower ℂ R S] [FaithfulSMul R S]
variable {J:Type} [Fintype J] {n:ℕ}
/-- A nontrivially valued torus point of a dominating affine family,
using only finitely many additional coefficient functions on the same
given base. No ideal/point over a postulated valued extension. -/
theorem valued_multisection (v:J→S) (gen:adjoin R (range v)=⊤)
    (z:Fin n→S) (units:∀i,IsUnit (z i)):
    ∃(P:Fin n→Polynomial R),(∀i,P i≠0)∧∃h:R,h≠0 ∧
    ∀(τ:ℕ→R→ₐ[ℂ]ℂ) (t:ℕ→ℝ), (∀k,τ k h≠0)→∀(a:∀i,↥(P i).support→ℤ) (B:ℝ),0≤B→
    (∀k i (j:↥(P i).support),|Real.log ‖τ k ((P i).coeff j.val)‖-t k*(a i j:ℝ)|≤B) →
    ∃ω:ℕ→S→ₐ[ℂ]ℂ,(∀k r,ω k (algebraMap R S r)=τ k r) ∧∃w:Fin n→ℚ,
      ∃φ:ℕ→ℕ,Tendsto φ atTop atTop∧∃u:Vec n,Torus u∧
        Tendsto (fun k i=>(Real.exp (-t (φ k)*(w i:ℝ)):ℂ)*ω (φ k) (z i)) atTop (𝓝 u):=by
  classical
  obtain ⟨P,pn,h,hn,sel⟩:=polynomial_multisection v gen z
  let I(i:Fin n):=↥(P i).support
  letI (i:Fin n):Nonempty (I i):=(Polynomial.support_nonempty.mpr (pn i)).to_subtype
  let b(i:Fin n)(j:I i):R:=(P i).coeff j.val
  have bn(i)(j:I i):b i j≠0:=Polynomial.mem_support_iff.mp j.2
  let D:R:=∏i,∏j:I i,b i j
  have dn:D≠0:=Finset.prod_ne_zero_iff.mpr fun i _=>Finset.prod_ne_zero_iff.mpr fun j _=>bn i j
  refine ⟨P,pn,h*D,mul_ne_zero hn dn,?_⟩
  intro τ t ok a B bp ord
  have hgood(k):τ k h≠0 ∧ τ k D≠0:=by have e:=ok k;rw [map_mul] at e;exact mul_ne_zero_iff.mp e
  have coeff(k i)(j:I i):τ k (b i j)≠0:=by
    have e:τ k (∏i,∏j:I i,b i j)≠0:=(hgood k).2
    simp only [map_prod] at e
    exact Finset.prod_ne_zero_iff.mp (Finset.prod_ne_zero_iff.mp e _ (Finset.mem_univ i)) _ (Finset.mem_univ j)
  choose ω base eq using fun k=>sel (τ k) (hgood k).1
  refine ⟨ω,base,?_⟩
  let y(k:ℕ):Vec n:=fun i=>ω k (z i)
  have tor(k):Torus (y k):=fun i=>((units i).map (ω k)).ne_zero
  have sum(k i):∑j:I i,τ k (b i j)*y k i ^ j.val=0:=by
    rw [Finset.sum_coe_sort (P i).support (fun j=>τ k ((P i).coeff j)*y k i^j)]
    change (∑j∈(P i).support,(τ k).toRingHom ((P i).coeff j)*(ω k (z i))^j)=0
    simpa only [Polynomial.eval₂_eq_sum,Polynomial.sum] using eq k i
  exact multiroot_weight (fun i (j:I i)=>j.val) (fun _=>Subtype.val_injective) a (fun k i j=>τ k (b i j)) coeff y tor t B bp ord sum
end EAC.ResultI.Phase15
end

