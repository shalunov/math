module
public import WeightedPoleChange15
@[expose] public section
noncomputable section
open Set Module Matrix HahnSeries
namespace EAC.ResultI.Weighted15
variable {n : ℕ} {K:Type} [Field K] [CharZero K]

theorem coordinate_bound (l : ℤ) (z:Fin n→Series K)
    (cap : ∀i, (-(l:WithTop ℤ))≤(z i).orderTop) (v:Row n) :
    (-(l:WithTop ℤ))≤(rowSeries z v).orderTop := by
  rw [HahnSeries.le_orderTop_iff_forall]
  intro j hj
  have ev (i) := HahnSeries.le_orderTop_iff_forall.mp (cap i) j hj
  rw [rowSeries_apply]
  change (HahnSeries.coeff.addMonoidHom j) (∑ i,v i • z i)=0
  simp only [map_sum,map_zsmul,HahnSeries.coeff.addMonoidHom_apply,ev,smul_zero,Finset.sum_const_zero]

/-- The actual slow/fast pole filtration, including nontriviality and
properness of the slow block, the upper pole bound on every physical
integer row, and preservation of the exact order under every slow shift. -/
theorem physical_slow_fast (z:Fin n→Series K) (k l:ℕ)
    (cap:∀i, (-(l:WithTop ℤ))≤(z i).orderTop)
    (low : ∃r:Row n,r≠0 ∧ (-(k:WithTop ℤ))≤(rowSeries z r).orderTop)
    (high : ∃r:Row n,(rowSeries z r).orderTop < -(k:WithTop ℤ)) :
    ∃ (U H:Rows n n) (slow:Set (Fin n)), U*H=1 ∧ H*U=1 ∧ slow.Nonempty ∧ slow≠univ ∧
      (∀v:Row n, (-(k:WithTop ℤ))≤(rowSeries z (v ᵥ* U)).orderTop ↔ ∀ j∉slow,v j=0) ∧
      ∀v s:Row n,(∃j∉slow,v j≠0) → (∀j∉slow,s j=0) →
        ∃m:ℕ,k<m ∧ m≤l ∧ (rowSeries z (v ᵥ* U)).orderTop = -(m:WithTop ℤ) ∧
        (rowSeries z ((v+s) ᵥ* U)).orderTop = -(m:WithTop ℤ) := by
  obtain ⟨U,H,slow,uh,hu,ad⟩ := adapted_pole_change z (k:ℤ)
  have back (r:Row n) : (r ᵥ* H) ᵥ* U = r := by rw [vecMul_vecMul,hu,vecMul_one]
  obtain ⟨lo,lon,hlo⟩ := low
  obtain ⟨hi,hhi⟩ := high
  have nonempty : slow.Nonempty := by
    by_contra! emp
    have zero : lo ᵥ* H=0 := funext fun j=>(ad (lo ᵥ* H)).mp (by rw [back]; exact hlo) j (by simp [emp])
    exact lon ((back lo).symm.trans (by rw [zero,zero_vecMul]))
  have proper : slow≠univ := by
    intro e
    apply (not_le.mpr hhi)
    rw [←back hi]
    apply (ad _).mpr
    simp [e]
  refine ⟨U,H,slow,uh,hu,nonempty,proper,ad,?_⟩
  rintro v s ⟨j,hj,nj⟩ hs
  have un : (rowSeries z (v ᵥ* U)).orderTop < -(k:WithTop ℤ) :=
    lt_of_not_ge (fun ge=>nj ((ad v).mp ge j hj))
  have ords := (ad s).mpr hs
  have cap' := coordinate_bound (l:ℤ) z cap (v ᵥ* U)
  have nt := ne_top_of_lt un
  obtain ⟨val,eq⟩ := WithTop.ne_top_iff_exists.mp nt
  have gt : val < -(k:ℤ) := WithTop.coe_lt_coe.mp (eq ▸ un : (val:WithTop ℤ)< -(k:WithTop ℤ))
  have le : -(l:ℤ)≤val := WithTop.coe_le_coe.mp (eq ▸ cap' : -(l:WithTop ℤ)≤(val:WithTop ℤ))
  let m := (-val).toNat
  have hm : (m:ℤ) = -val := Int.toNat_of_nonneg (by omega)
  have exactOrd : (rowSeries z (v ᵥ* U)).orderTop = -(m:WithTop ℤ) := by
    rw [←eq]
    exact congrArg (fun z:ℤ=>(z:WithTop ℤ)) (by omega : val = -(m:ℤ))
  refine ⟨m,by omega,by omega,exactOrd,?_⟩
  rw [Matrix.add_vecMul,map_add,HahnSeries.orderTop_add_eq_left (un.trans_le ords),exactOrd]

end EAC.ResultI.Weighted15
end
