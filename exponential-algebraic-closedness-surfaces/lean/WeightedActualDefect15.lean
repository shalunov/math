module
public import WeightedDefectiveAngles15
public import WeightedExceptionalDirections15
public import WeightedPhysicalHit15
@[expose] public section
noncomputable section
open Set MvPolynomial
open scoped Classical
namespace EAC.ResultI.Weighted15
open Return14
variable {n:ℕ}

/-- A deficient projection of the actual irreducible weighted surface with
two individually nonzero coordinates lies on ONE nonzero binomial curve.
No normalization or division along a vanishing coordinate is assumed. -/
theorem actual_defective_relation {S:Set (Vec n)} (pr:ClosedPrime S) (P Q:Normal14.BP n) {a b:ℕ} (ap:0<a)
    (move:WeightedPairImage S (fun z=>eval z P) (fun z=>eval z Q) a b)
    (bad:¬Dominant S (fun z=>![eval z P,eval z Q])) (nx:∃z∈S,eval z P≠0) (ny:∃z∈S,eval z Q≠0):
    ∃c:ℂ,c≠0 ∧ ∀z∈S,(eval z Q)^a=c*(eval z P)^b:=by
  let T:Finset ℂ:=(finite_weight_slopes ap move bad).toFinset
  let E:=fun c:ℂ=>Q^a-C (c^a)*P^b
  have pi:=coordPrime S pr
  letI :(coordIdeal S).IsPrime:=pi
  have van:P*(∏c∈T,E c)∈coordIdeal S:=by
    intro z zs
    rw [map_mul];by_cases zero:eval z P=0
    · simp [zero]
    · obtain ⟨t,tt⟩:=IsAlgClosed.exists_pow_nat_eq (eval z P)⁻¹ ap
      have tn:t≠0:=fun h=>by simp [h,ap.ne'] at tt;exact zero tt.symm
      obtain ⟨w,ws,p,q⟩:=move z zs t tn
      dsimp only at p q
      have norm:eval w P=1:=by rw [p,tt,inv_mul_cancel₀ zero]
      have mem:eval w Q∈T:=by simpa [T] using (show eval w Q∈(fun z=>eval z Q) '' {z∈S|eval z P=1} from ⟨w,⟨ws,norm⟩,rfl⟩)
      have res:(eval w Q)^a*(eval z P)^b=(eval z Q)^a:=by
        rw [q,mul_pow,←pow_mul,Nat.mul_comm b a,pow_mul]
        calc _=((t^a)*(eval z P))^b*(eval z Q)^a:=by rw [mul_pow];ring
             _=_:=by rw [tt,inv_mul_cancel₀ zero,one_pow,one_mul]
      rw [map_prod];apply mul_eq_zero_of_right;apply Finset.prod_eq_zero mem
      simp [E,res]
  have no:P∉coordIdeal S:=by obtain ⟨z,zs,nz⟩:=nx;exact fun h=>nz (h z zs)
  have prod:= (pi.mem_or_mem van).resolve_left no
  obtain ⟨c,_,hc⟩:=Ideal.IsPrime.prod_mem_iff.mp prod
  have good (z) (zs:z∈S):(eval z Q)^a=c^a*(eval z P)^b:=sub_eq_zero.mp (by simpa [E] using hc z zs)
  refine ⟨c^a,?_,good⟩
  intro zero;obtain ⟨z,zs,nz⟩:=ny
  exact pow_ne_zero _ nz (by rw [good z zs,zero,zero_mul])

theorem actual_defective_angle {S:Set (Vec n)} (pr:ClosedPrime S) (P Q:Normal14.BP n) {a b:ℕ} (ap:0<a) (bp:0<b)
    (move:WeightedPairImage S (fun z=>eval z P) (fun z=>eval z Q) a b)
    (bad:¬Dominant S (fun z=>![eval z P,eval z Q])) (nx:∃z∈S,eval z P≠0) (ny:∃z∈S,eval z Q≠0):
    ∃δ:ℝ,0<δ ∧ ∀z∈S,(eval z P).im≠0→(eval z Q).im=0→δ*‖eval z P‖≤|(eval z P).im|:=by
  obtain ⟨c,cn,eq⟩:=actual_defective_relation pr P Q ap move bad nx ny
  obtain ⟨δ,dp,bd⟩:=defective_angle_gap a b bp c cn
  exact ⟨δ,dp,fun z zs pn qr=>bd _ _ pn qr (eq z zs)⟩
end EAC.ResultI.Weighted15
end
