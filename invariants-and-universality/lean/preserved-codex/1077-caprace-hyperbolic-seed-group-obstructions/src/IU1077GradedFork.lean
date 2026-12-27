import IU1077PrimeObstruction
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
open scoped Classical
namespace IU1077.Graded.Parameters
noncomputable section
open Presentation Graded Function Subgroup
variable (P : Parameters)

/-- Under the numerical conditions alone, either a concrete word
obstruction remains or the very presentation supplies the monster. -/
theorem graded_fork (hd : 3 ≤ P.d) (hg : 2 ≤ P.gaps) (hp : P.gaps < P.p.val) :
    P.sphere_failure ∨ P.disk_failure ∨ P.long_pair ∨
      (Monster P.GroupAtInfinity P.p ∧
        Nonempty (Cover.Multiplier P.GroupAtInfinity ≃* FreeCentre)) := by
  by_cases hr : Injective (read P.relator)
  · rcases P.graded_alternatives hd hg hp with s|⟨_,_,d|c|m⟩
    · exact .inl s
    · exact .inr (.inl d)
    · obtain ⟨K,k,A,_,ht,hn,hm,⟨w,hw,hw'⟩,_⟩ := c
      have hb : K ≠ ⊥ := fun e => hn (mem_bot.mp (e ▸ hm))
      have hs : Nat.card K ≠ P.p.val := by
        intro e
        have : Finite K := Nat.finite_of_card_ne_zero (e.trans_ne P.p.property.ne_zero)
        have h : zpowers (value P.limitMap A) = K :=
          Subgroup.eq_of_le_of_card_ge (zpowers_le.mpr hm) (by rw [e,P.cyclic_size hn])
        exact hw' (h.symm ▸ hw)
      exact .inr (.inr (.inl (P.long_pair_of_failure hr hb ht hs)))
    exact .inr (.inr (.inr m))
  exact .inl (graded_obstruction P.relator P.rank hr)

end
end IU1077.Graded.Parameters
