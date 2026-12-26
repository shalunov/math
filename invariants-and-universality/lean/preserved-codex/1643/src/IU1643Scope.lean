import IU1643Ground

namespace InvariantsUniversality.FixedMoving.FOL
open Cardinal Order T F
noncomputable section
open scoped Classical

open InvariantsUniversality.MissingColors
/-- The extra uncountable reading in the printed proof is kept separate.
There is an infinite set strictly smaller than the carrier. -/
def uncountableSet := ex (both (infiniteSet 0) (neg (injects (v 2) (v 1))))
def uncountableComparison (b : Bool) :=
  all (imp uncountableSet (imp (universal b) (universal (!b))))

theorem carrier_card {K : Type} (i : K ↪ Z.{0}) : (carrier i).card = #K := by
  have q : K ≃ ↥(carrier i) := Equiv.ofBijective (fun x => ⟨i x,ZFSet.mem_range_self _⟩) (by
    constructor
    · exact fun _ _ h => i.injective (congrArg Subtype.val h)
    · rintro ⟨y,hy⟩
      obtain ⟨x,rfl⟩ := ZFSet.mem_range.mp hy
      exact ⟨x,rfl⟩)
  apply Cardinal.lift_inj.{0,1}.mp
  rw [← ZFSet.cardinalMk_coe_sort]
  have h := Cardinal.mk_congr (q.symm.trans Equiv.ulift.symm)
  simpa only [mk_uLift] using h

theorem uncountable_sat (e : Env.{0}) (h : ℵ₀ < (e 0).card) :
    sat e uncountableSet := by
  let i := labelCode (ℵ₀ : Cardinal.{0})
  have n : (carrier i).card = ℵ₀ := (carrier_card i).trans (label_card _)
  rw [uncountableSet,sat_ex]
  refine ⟨carrier i,(sat_both ..).mpr ⟨(sat_infinite ..).mpr
    (inf_carrier i (label_card _).ge),?_⟩⟩
  simp only [injects,sat_neg,sat_ex,sat_both,sat,T.sub,skip,ev,push,injection_iff]
  exact (n.trans_lt h).not_ge

theorem uncountable_consequence {b : Bool} (d : Proof ZFC (uncountableComparison b))
    {k : Cardinal.{0}} (hk : ℵ₀ < k) :
    Realizes (Label k) b → Realizes (Label k) (!b) := by
  let i := labelCode k
  let e : Env.{0} := fun _ => ∅
  have h := sound sat_zfc d e
  have inf := uncountable_sat (push (carrier i) e) (hk.trans_eq
    ((carrier_card i).trans (label_card _)).symm)
  exact fun yes => (interpretation i _).mp ((sat_universal _ _).mp
    (h _ inf ((sat_universal _ _).mpr ((interpretation i _).mpr yes))))

theorem no_uncountable_moving_to_fixed : ¬ Proof ZFC (uncountableComparison true) := by
  obtain ⟨_,_,hm,no⟩ := beth_omega_witness.{0}
  have hk : ℵ₀ < ℶ_ (Ordinal.omega0 : Ordinal.{0}) :=
    (aleph0_lt_aleph_one.trans (aleph_lt_aleph.mpr Ordinal.one_lt_omega0)).trans_le
      (aleph_le_beth _)
  exact fun d => no (separate_of_common (fixed_iff.mp
    (uncountable_consequence d hk (moving_iff.mpr hm))))

/-- No construction of the LMSW model is asserted. -/
theorem lmsw_nonprovability (gap : (ℵ₁ : Cardinal.{0}) < 𝔠)
    (univ : Sierpinski (Label (ℵ₁ : Cardinal.{0}))) :
    ¬ Proof ZFC (uncountableComparison false) := by
  obtain ⟨⟨yes,no⟩,_⟩ := lmsw_uncountable gap univ
  exact fun d => no (moving_iff.mp
    (uncountable_consequence d aleph0_lt_aleph_one (fixed_iff.mpr yes)))

end
end InvariantsUniversality.FixedMoving.FOL
