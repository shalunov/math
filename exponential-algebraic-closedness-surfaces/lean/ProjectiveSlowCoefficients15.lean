module
public import ProjectiveGaussScaled15
public import ProjectiveOriginalOrders15
public import ProjectivePeakDegree15
@[expose] public section
noncomputable section
open Set IsLocalRing IsDiscreteValuationRing Polynomial Algebra
namespace EAC.ResultI.Pivot15.Gauss
open Weighted15
variable {D:Type} [CommRing D] [IsDomain D] [IsDiscreteValuationRing D] [Algebra ℂ D] {n m:ℕ}
/-- Factor out the smallest slow numerator order. Failure of the positive
alternative means all slow physical rows are already regular in the
chosen DVR (including identically zero rows). -/
theorem slow_split (π:D) (ir:Irreducible π) (s:D) (l:ℕ) (sl:addVal D s=l)
    (b:Fin m→D) (van:∀i,residue D (b i)=0):
    (∀i,s∣b i) ∨ ∃q:ℕ,0<q ∧ q<l ∧ ∃v:Fin m→D,(∀i,b i=π^q*v i) ∧ ∃i,residue D (v i)≠0:=by
  classical
  by_cases hh:∀i,s∣b i
  · exact Or.inl hh
  right;push_neg at hh;obtain ⟨j,hj⟩:=hh
  haveI : Nonempty (Fin m):=⟨j⟩
  obtain ⟨i,_,small⟩:=Finset.exists_min_image Finset.univ (fun i=>addVal D (b i)) Finset.univ_nonempty
  have less:addVal D (b i)<l:=by
    rw [←sl];exact lt_of_le_of_lt (small j (Finset.mem_univ _)) (lt_of_not_ge (fun ge=>hj (addVal_le_iff_dvd.mp ge)))
  obtain ⟨q,eq⟩:=ENat.ne_top_iff_exists.mp (lt_of_lt_of_le less le_top).ne
  have pos:=positive_order ((residue_eq_zero_iff _).mp (van i))
  rw [←eq] at pos less
  have πq:addVal D (π^q)=q:=by simp [addVal_pow,addVal_uniformizer ir]
  choose v hv using fun a=> (addVal_le_iff_dvd (a:=π^q) (b:=b a)).mp
    (πq ▸ eq ▸ small a (Finset.mem_univ _))
  refine ⟨q,by exact_mod_cast pos,by exact_mod_cast less,v,hv,i,?_⟩
  have vv:=congrArg (addVal D) (hv i)
  rw [addVal_mul,πq,←eq] at vv
  intro z
  have po:=positive_order ((residue_eq_zero_iff _).mp z)
  have gt:(q:ℕ∞)<q+addVal D (v i):=by
    by_cases ztop : addVal D (v i)=⊤
    · simp [ztop]
    obtain ⟨e,ee⟩:=ENat.ne_top_iff_exists.mp ztop
    rw [←ee] at po ⊢
    exact_mod_cast Nat.lt_add_of_pos_right (by exact_mod_cast po : 0<e)
  exact gt.ne vv

/-- Both physical scales in one *actual polynomial chart over D*. The
coefficients c,d are the units after cancelling the true physical
denominator s; the two products in Frac(D) are exact identities. -/
theorem coefficients (π:D) (ir:Irreducible π) (s:D) (l:ℕ) (sl:addVal D s=l)
    (u:Fin n→D) (a b:Fin n) (one:u a=1) (moving:Transcendental ℂ (residue D (u b)/residue D (u a)))
    (row:Fin m→D) (van:∀j,residue D (row j)=0) (polar:¬∀j,s∣row j):
    ∃k:ℕ,0<k ∧ k<l ∧ ∃c:Fin n→D,∃d:Fin m→D,
      (∀i,algebraMap D (FractionRing D) (c i)=(algebraMap D (FractionRing D) π)^l*
        (algebraMap D (FractionRing D) (u i)/algebraMap D (FractionRing D) s)) ∧
      (∀j,algebraMap D (FractionRing D) (d j)=(algebraMap D (FractionRing D) π)^k*
        (algebraMap D (FractionRing D) (row j)/algebraMap D (FractionRing D) s)) ∧
      residue D (c a)≠0 ∧ Transcendental ℂ (residue D (c b)/residue D (c a)) ∧ ∃j,residue D (d j)≠0:=by
  obtain ⟨q,qp,ql,v,eq,j,jv⟩:=(slow_split π ir s l sl row van).resolve_left polar
  have ns:=val_ne_zero sl
  obtain ⟨m,h,he⟩:=eq_unit_mul_pow_irreducible ns ir
  have ml:m=l:=by
    apply ENat.coe_inj.mp
    exact ((addVal_def s h ir m he).symm.trans sl)
  subst m
  let k:=l-q
  let c (i:Fin n):=u i*↑h⁻¹
  let e (i:Fin _):=v i*↑h⁻¹
  have un:residue D (h:D)≠0:= (h.isUnit.map (residue D)).ne_zero
  have un':residue D (↑h⁻¹:D)≠0:= (h⁻¹.isUnit.map (residue D)).ne_zero
  have nn:algebraMap D (FractionRing D) (h:D)≠0:=(h.isUnit.map _).ne_zero
  have pn:algebraMap D (FractionRing D) π≠0:=fun hz=>ir.ne_zero ((IsFractionRing.injective _ _) (hz.trans (map_zero _).symm))
  have conv:(algebraMap D (FractionRing D) (↑h⁻¹:D))=(algebraMap D (FractionRing D) (h:D))⁻¹:=by
    apply mul_left_cancel₀ nn;rw [←map_mul,Units.mul_inv,map_one,mul_inv_cancel₀ nn]
  refine ⟨k,by dsimp [k];omega,by dsimp [k];omega,c,e,?_,?_,?_,?_,?_⟩
  · intro i;simp only [c,he,map_mul,map_pow,conv];field_simp
  · intro i;simp only [e,he,eq i,map_mul,map_pow,conv]
    have leq:l=k+q:=by dsimp [k];omega
    rw [leq,pow_add];field_simp
  · simpa [c,one] using un'
  · have can:residue D (c b)/residue D (c a)=residue D (u b)/residue D (u a):=by
      simp only [c,map_mul];exact mul_div_mul_right _ _ un'
    exact can ▸ moving
  exact ⟨j,by simpa [e] using mul_ne_zero jv un'⟩
end EAC.ResultI.Pivot15.Gauss
end
