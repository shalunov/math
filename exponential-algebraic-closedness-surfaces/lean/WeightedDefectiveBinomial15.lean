module
public import WeightedOrbitSlopes15
@[expose] public section
noncomputable section
open Set
namespace EAC.ResultI.Weighted15

theorem product_vanish_factor {n:ℕ} {S:Set (Vec n)} (hs:ClosedPrime S)
    (g:ℂ→Vec n→ℂ) (pg:∀c,Poly (g c)) (T:Finset ℂ)
    (zero:∀z∈S,∏c∈T,g c z=0) : ∃c∈T,∀z∈S,g c z=0 := by
  classical
  induction T using Finset.induction_on with
  | empty=>obtain ⟨z,hz⟩:=hs.1;simp at zero;exact (zero _ hz).elim
  | @insert c T cn ih=>
    rcases hs.2.2 (g c) (fun z=>∏b∈T,g b z) (pg c) (Poly.finprod T g pg)
      (fun z hz=>by simpa [Finset.prod_insert cn] using zero z hz) with h|h
    · exact ⟨c,Finset.mem_insert_self ..,h⟩
    · obtain ⟨d,hd,ok⟩:=ih h;exact ⟨d,Finset.mem_insert_of_mem hd,ok⟩

/-- A genuinely deficient nonvanishing weighted pair on an irreducible
locus obeys a single binomial relation everywhere: no field closure
or one-parameter-orbit assumption. -/
theorem defective_pair_binomial {n a b:ℕ} {S:Set (Vec n)} {x y:Vec n→ℂ}
    (hs:ClosedPrime S) (px:Poly x) (py:Poly y) (pos:0<a)
    (act:WeightedPairImage S x y a b) (bad:¬Dominant S (fun z=>![x z,y z]))
    (xn:∃z∈S,x z≠0) (yn:∃z∈S,y z≠0) :
    ∃c:ℂ,c≠0 ∧ ∀z∈S,y z^a=c*x z^b := by
  classical
  let slopes:=y '' {z∈S|x z=1}
  have fs:slopes.Finite:=finite_weight_slopes pos act bad
  let T:Finset ℂ:=fs.toFinset.image (fun v=>v^a)
  let g (c:ℂ) (z:Vec n):=y z^a-c*x z^b
  have pg (c:ℂ):Poly (g c):=(py.pow a).sub ((Poly.c c).mul (px.pow b))
  have vanish:∀z∈S,x z*(∏c∈T,g c z)=0:=by
    intro z zs
    by_cases zero:x z=0
    · rw [zero,zero_mul]
    apply mul_eq_zero_of_right
    obtain ⟨u,hu⟩:=IsAlgClosed.exists_pow_nat_eq (x z)⁻¹ pos
    have un:u≠0:=by intro eq;simp [eq,pos.ne'] at hu;exact zero hu.symm
    obtain ⟨w,ws,hx,hy⟩:=act z zs u un
    have normal:x w=1:=by rw [hx,hu,inv_mul_cancel₀ zero]
    have mem:y w^a∈T:=Finset.mem_image.mpr ⟨y w,fs.mem_toFinset.mpr ⟨w,⟨ws,normal⟩,rfl⟩,rfl⟩
    apply Finset.prod_eq_zero mem
    unfold g
    rw [hy,mul_pow,←pow_mul,Nat.mul_comm b a,pow_mul,hu,inv_pow]
    field_simp;ring
  rcases hs.2.2 x _ px (Poly.finprod T g pg) vanish with v|v
  · obtain ⟨z,hz,ne⟩:=xn;exact (ne (v z hz)).elim
  obtain ⟨c,_,ok⟩:=product_vanish_factor hs g pg T v
  have e(z)(hz:z∈S):y z^a=c*x z^b:=sub_eq_zero.mp (ok z hz)
  refine ⟨c,?_,e⟩
  intro zero
  obtain ⟨z,hz,nz⟩:=yn
  exact (pow_ne_zero a nz) (by rw [e z hz,zero,zero_mul])
end EAC.ResultI.Weighted15
end
