module
public import WeightedLeafRestrictedForms16
@[expose] public section
noncomputable section
open Set Filter Topology Matrix Algebra MvPolynomial Cardinal
namespace EAC.ResultI.Weighted15.Leaf16
open Count.HP.Path Count.HP.Path.Forms StrictCone
variable {k:ℕ}
/-- In codimension one the old differential equations determine every
derivative over the old field, up to one common (possibly meromorphic)
nonvanishing speed. No arbitrary arc parameter is assumed rational. -/
theorem normalized_derivatives (L:IntermediateField ℂ Mero.M)(deg:trdeg ℂ L=(k+1:ℕ))
    (x y:Fin k→L)(li:LinearIndependent Mero.M (fun i=>omega (x i:Mero.M) (y i:Mero.M)))
    (kill:∀i,omega (x i:Mero.M) (y i:Mero.M) Mero.D=0)(u:L)(un:Mero.D (u:Mero.M)≠0):
    ∀z:L,(Mero.D (u:Mero.M))⁻¹*Mero.D (z:Mero.M)∈L:=by
  classical
  intro z;by_contra no
  let F:Fin 2→FormsOn Mero.M:=![d Mero.M u,d Mero.M z]
  let v:=Sum.elim (fun i=>omega (x i:Mero.M) (y i:Mero.M)) F
  have lin2(c:Fin 2→L)(h:∑j,c j • F j Mero.D=0):∀j,c j=0:=by
    rw [Fin.sum_univ_two] at h
    change (c 0:Mero.M)*Mero.D (u:Mero.M)+(c 1:Mero.M)*Mero.D (z:Mero.M)=0 at h
    have c1:c 1=0:=by
      by_contra nz
      have ne:(c 1:Mero.M)≠0:=by exact_mod_cast nz
      apply no
      have eq:(Mero.D (u:Mero.M))⁻¹*Mero.D (z:Mero.M)=((-(c 0)/(c 1):L):Mero.M):=by
        push_cast;field_simp [un,ne];linear_combination h
      rw [eq];exact Subtype.property _
    rw [c1] at h
    simp only [ZeroMemClass.coe_zero,zero_mul,add_zero,mul_eq_zero,un,or_false] at h
    intro j;fin_cases j
    · exact_mod_cast h
    · exact c1
  have ind:LinearIndependent L v:=by
    apply Fintype.linearIndependent_iff.mpr;intro c zero
    rw [Fintype.sum_sum_type] at zero
    have ev:=congrFun zero Mero.D
    have eq:∑j,c (Sum.inr j) • F j Mero.D=0:=by
      simpa only [v,Sum.elim_inl,Sum.elim_inr,Pi.add_apply,Finset.sum_apply,Pi.smul_apply,kill,smul_zero,Finset.sum_const_zero,zero_add,Pi.zero_apply] using ev
    have h1:=lin2 _ eq
    have h0:∑i,c (.inl i) • omega (x i:Mero.M) (y i:Mero.M)=0:=by
      simpa only [v,Sum.elim_inl,Sum.elim_inr,h1,zero_smul,Finset.sum_const_zero,add_zero] using zero
    exact fun j=>Sum.rec (Fintype.linearIndependent_iff.mp (li.restrict_scalars' L) _ h0) h1 j
  have mem(i):v i∈resSpan L:=by
    rcases i with i|i
    · exact omega_in L _ _
    · fin_cases i
      · exact d_in L u
      · exact d_in L z
  have bad:=(ind.codRestrict _ mem).cardinal_le_rank.trans ((res_rank L).trans_eq deg)
  simp only [Cardinal.mk_sum,Cardinal.mk_fin,Nat.cast_add,Nat.cast_one] at bad
  have bound:((k:Cardinal)+2)≤(k:Cardinal)+1:=by simpa using bad
  exact (by omega : ¬k+2≤k+1) (by exact_mod_cast bound)
theorem rational_speed (L:IntermediateField ℂ Mero.M)(u:L)(un:Mero.D (u:Mero.M)≠0)
    (inside:∀z:L,(Mero.D (u:Mero.M))⁻¹*Mero.D (z:Mero.M)∈L):
    ∃δ:Derivation ℂ L L,∀z:L,(Mero.D (u:Mero.M))⁻¹*Mero.D (z:Mero.M)=(δ z).val:=by
  let a:=(Mero.D (u:Mero.M))⁻¹
  let Δ:Derivation ℂ L Mero.M:=(a • Mero.D).compAlgebraMap L
  let d₀:L→ₗ[ℂ]L:={toFun:=fun z=>⟨Δ z,inside z⟩,map_add':=fun x y=>Subtype.ext (map_add Δ x y),map_smul':=fun c x=>Subtype.ext (Δ.map_smul c x)}
  exact ⟨Derivation.mk' d₀ (fun x y=>Subtype.ext (Δ.leibniz x y)),fun _=>rfl⟩
end EAC.ResultI.Weighted15.Leaf16
end
