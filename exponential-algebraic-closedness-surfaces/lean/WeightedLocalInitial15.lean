module
public import WeightedLaurentBranch15
@[expose] public section
noncomputable section
open Set HahnSeries
namespace EAC.ResultI.Weighted15
open Count.HP.Path.Relative.Slab
variable {n:ℕ} {K:Type} [Field K]

def localBranch (w:Fin n→ℕ) (pos:∀i,w i≠0) :
    MvPowerSeries (Fin n) K →+* Branch K n :=
  (ofPowerSeries ℤ _).comp ((PowerSeries.map residueIncl).comp (crossingSubst w pos))

theorem local_regular (w:Fin n→ℕ) (pos:∀i,w i≠0) (f:MvPowerSeries (Fin n) K) :
    ∀j∈(localBranch w pos f).support, 0≤j := by
  intro j hj
  change j∈(ofPowerSeries ℤ _ _).support at hj
  rw [ofPowerSeries_apply] at hj
  obtain ⟨b,_,rfl⟩ := support_embDomain_subset hj
  exact Int.natCast_nonneg b

theorem expansion_zero (w:Fin n→ℕ) (pos:∀i,w i≠0) (f:MvPowerSeries (Fin n) K) :
    PowerSeries.coeff 0 (weightedExpansion w pos f)=MvPolynomial.C (MvPowerSeries.coeff 0 f) := by
  letI := Finsupp.nonTorsionWeight_of ℕ w pos
  apply MvPolynomial.ext
  intro m
  rw [expansion_coeff,MvPolynomial.coeff_C]
  by_cases hm:m=0
  · subst m; simp
  · have hn : Finsupp.weight w m ≠ 0 := (Finsupp.weight_eq_zero_iff_eq_zero w).not.mpr hm
    simp [hn,hm,Ne.symm hm]

theorem local_constant (w:Fin n→ℕ) (pos:∀i,w i≠0) (f:MvPowerSeries (Fin n) K) :
    (localBranch w pos f).coeff 0 = residueMonomial (0:Row n) (MvPowerSeries.coeff 0 f) := by
  change (ofPowerSeries ℤ _ (PowerSeries.map residueIncl (weightedExpansion w pos f))).coeff (0:ℕ) = _
  rw [ofPowerSeries_apply_coeff,PowerSeries.coeff_map,expansion_zero]
  change algebraMap (LaurentRing K n) _ (polynomialIncl (AddMonoidAlgebra.single 0 _)) = _
  rw [incl_single,map_zero]
  rfl

theorem residueMonomial_ne {a:Row n} {c:K} (hc:c≠0) : residueMonomial a c≠0 := by
  intro h
  apply (AddMonoidAlgebra.single_ne_zero.mpr hc : (AddMonoidAlgebra.single a c : LaurentRing K n)≠0)
  apply IsFractionRing.injective (LaurentRing K n) (ResidueField K n)
  exact h.trans (map_zero _).symm

theorem local_unit_initial (w:Fin n→ℕ) (pos:∀i,w i≠0) (f:MvPowerSeries (Fin n) K)
    (unit:MvPowerSeries.coeff 0 f≠0) :
    (localBranch w pos f).orderTop=0 ∧
    (localBranch w pos f).leadingCoeff=residueMonomial 0 (MvPowerSeries.coeff 0 f) := by
  have z : (localBranch w pos f).coeff 0 ≠0 := by rw [local_constant]; exact residueMonomial_ne unit
  have ord : (localBranch w pos f).orderTop=((0:ℤ):WithTop ℤ) :=
    orderTop_eq_of_le ((HahnSeries.mem_support _ _).mpr z) (local_regular w pos f)
  refine ⟨ord,?_⟩
  rw [HahnSeries.leadingCoeff,ord]
  exact local_constant w pos f

theorem series_monomial {S:Type} [Field S] (j:ℕ) (a:S) :
    (ofPowerSeries ℤ S (PowerSeries.monomial j a))=HahnSeries.single (j:ℤ) a := by
  ext k
  by_cases kn : 0≤k
  · obtain ⟨i,rfl⟩:=Int.eq_ofNat_of_zero_le kn
    rw [ofPowerSeries_apply_coeff,PowerSeries.coeff_monomial]
    simp [HahnSeries.coeff_single,eq_comm]
  · rw [HahnSeries.coeff_single]
    have ne:k≠(j:ℤ) := by omega
    rw [if_neg ne]
    rw [ofPowerSeries_apply]
    apply embDomain_notin_image_support
    rintro ⟨i,_,rfl⟩
    exact kn (Int.natCast_nonneg _)

theorem local_monomial (w:Fin n→ℕ) (pos:∀i,w i≠0) (e:Fin n→₀ℕ) (a:K) :
    localBranch w pos (MvPowerSeries.monomial e a) =
    HahnSeries.single ((Finsupp.weight w e:ℕ):ℤ) (residueMonomial (exps e) a) := by
  change ofPowerSeries ℤ _ (PowerSeries.map residueIncl (weightedExpansion w pos _))=_
  rw [expansion_monomial]
  have h : PowerSeries.map residueIncl (PowerSeries.monomial (Finsupp.weight w e) (MvPolynomial.monomial e a)) =
      PowerSeries.monomial (Finsupp.weight w e) (residueMonomial (exps e) a) := by
    apply PowerSeries.ext; intro m
    rw [PowerSeries.coeff_map,PowerSeries.coeff_monomial,PowerSeries.coeff_monomial]
    split_ifs
    · change algebraMap (LaurentRing K n) _ (polynomialIncl (AddMonoidAlgebra.single e a))=_
      rw [incl_single]; rfl
    · exact map_zero _
  rw [h,series_monomial]

theorem total_on_local {A:Type} [CommRing A] (w:Fin n→ℕ) (pos:∀i,w i≠0)
    (ι:A→+*MvPowerSeries (Fin n) K) (a:A) :
    totalLaurent w pos ι (Polynomial.C a) = localBranch w pos (ι a) := by
  simp [totalLaurent,localBranch,total_C]; rfl

end EAC.ResultI.Weighted15
end
