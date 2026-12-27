import TestLists1796

/-! Exact coverage of Boolean neighborhood profiles. Both sides use precisely
the same class of fields. The lower bound also allows arbitrary Host targets. -/
noncomputable section
namespace FixedCardinal.SectionHost
open Cardinal InvariantsUniversality.ModelHistory
universe u

def Fits (U V : Field.{u}) : Prop := receivesValue V (presentation U) = ⊤

def TestNumber (P : Field.{u} → Prop) : Prop :=
  Exact P Fits (2 ^ K) ∧
  ∀ (J : Type u) (G : J → Host C.{u} K) (b : C.{u}), b ≠ ⊥ →
    (∀ V, P V → b ≤ ⨆ j, receivesValue V (G j)) → 2 ^ K ≤ #J

theorem exact_tests (h : GCH.{u}) {P : Field.{u} → Prop} (b : Blocks P) :
    TestNumber P := by
  have low (J : Type u) (G : J → Host C.{u} K) (p : C.{u}) (hp : p ≠ ⊥)
      (cov : ∀ V, P V → p ≤ ⨆ j, receivesValue V (G j)) : 2 ^ K ≤ #J := by
    by_contra! hs
    obtain ⟨V,hv,e⟩ := b J hs G
    exact hp (bot_unique ((cov V hv).trans_eq (iSup_eq_bot.mpr e)))
  refine ⟨exact_of_upper_lower ?_ ?_,low⟩
  · let S := {a : Profile.{u} | ∃ V, P V ∧ profile V = a}
    choose H good eq using fun a : S => a.property
    refine ⟨S,H,(mk_subtype_le _).trans (profile_card h),good,fun V hv => ?_⟩
    let a : S := ⟨profile V,V,hv,rfl⟩
    exact ⟨a,profile_match (H a) V (eq a)⟩
  · intro J H cov
    refine low J (fun j => presentation (H j)) ⊤ top_ne_bot ?_
    intro V hv
    obtain ⟨j,hj⟩ := cov.2 V hv
    exact le_iSup_of_le j (show receivesValue V (presentation (H j)) = ⊤ from hj).ge

theorem all_test_numbers (h : GCH.{u}) :
    TestNumber (GroupField (allMetricClass K.{u})) ∧
    TestNumber (GroupField (metricAbelianClass K.{u})) ∧
    TestNumber (GroupField (abelianClass K.{u})) ∧
    (∀ T : Set GroupIdentity, NontrivialVariety.{u} T →
      TestNumber (GroupField (metricClass K.{u} T))) ∧
    ∀ p : ℝ, 2 < p → TestNumber (BanachField.{u} p) := by
  obtain ⟨a,b,c,d,e⟩ := all_blocks h
  exact ⟨exact_tests h a,exact_tests h b,exact_tests h c,fun t ht => exact_tests h (d t ht),
    fun p hp => exact_tests h (e p hp)⟩

end FixedCardinal.SectionHost
