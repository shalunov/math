import Arithmetic
import Omission
import Hilbert
import DenseGroups
import DenseBanach

/-!
# Fixed-cardinal Shkarin conclusions, with explicit model hypotheses

The ground implication uses GCH. The second implication uses only the two
omissions from the extension. The p = 2 assertion is
unconditional at every infinite density. These are ordinary theorems and
do not internalize the metatheory of forcing.
-/

namespace FixedCardinal
open Cardinal ClarksonHost InvariantsUniversality.ModelHistory
universe u

def Positive (κ : Cardinal.{u}) : Prop :=
  Universal (allMetricClass κ) ∧
  Universal (metricAbelianClass κ) ∧
  Universal (abelianClass κ) ∧
  (∀ T : Set GroupIdentity, NontrivialVariety.{u} T → Universal (metricClass κ T)) ∧
  ∀ p : ℝ, 2 < p → BanachUniversal κ p

/-- Separate negative assertions, including each individual variety
and each individual exponent. -/
def Negative (κ : Cardinal.{u}) : Prop :=
  (¬Universal (allMetricClass κ)) ∧
  (¬Universal (metricAbelianClass κ)) ∧
  (¬Universal (abelianClass κ)) ∧
  (∀ T : Set GroupIdentity, NontrivialVariety.{u} T → ¬ Universal (metricClass κ T)) ∧
  ∀ p : ℝ, 2 < p → ¬ BanachUniversal κ p

def ExactLists (κ : Cardinal.{u}) : Prop :=
  Exact (allMetricClass κ) TGroup.Receives (2 ^ κ) ∧
  Exact (metricAbelianClass κ) TGroup.Receives (2 ^ κ) ∧
  Exact (abelianClass κ) TGroup.Receives (2 ^ κ) ∧
  (∀ T : Set GroupIdentity, NontrivialVariety.{u} T →
    Exact (metricClass κ T) TGroup.Receives (2 ^ κ)) ∧
  ∀ p : ℝ, 2 < p → Exact (Banach.Eligible κ p) Banach.Receives (2 ^ κ)

theorem positives {κ : Cardinal.{u}} (hκ : ℵ₀ < κ) (hpow : (2 : Cardinal) ^< κ = κ) :
    Positive κ := by
  have hall : allMetricClass κ = metricClass κ ∅ := by
    funext G
    apply propext
    simp [allMetricClass, metricClass, SatisfiesGroupIdentities]
  have hab : metricAbelianClass κ = metricClass κ abelianLaw := by
    funext G
    apply propext
    simp only [metricAbelianClass, metricClass, TGroup.Abelian, abelianLaw_iff]
  exact ⟨hall.symm ▸ metric_universal ∅ hκ hpow,
    hab.symm ▸ metric_universal abelianLaw hκ hpow, abelian_universal hκ hpow,
    fun T _ => metric_universal T hκ hpow, fun _ hp => banach_universal hp hκ hpow⟩

theorem exact_lists {κ θ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ) (hθ : θ ≤ κ)
    (om : Omission κ θ) : ExactLists κ := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact exact_of_upper_lower (all_metric_upper_infinite hκ)
      (group_lower om hθ _ (fun _ h => ⟨h.1,Or.inl h.2⟩) 2 Nat.prime_two
        (fun _ h _ => ⟨h.1,h.2.1⟩))
  · exact exact_of_upper_lower (metric_abelian_upper_infinite hκ)
      (group_lower om hθ _ (fun _ h => ⟨h.1,Or.inl h.2.1⟩) 2 Nat.prime_two
        (fun _ h _ => h))
  · exact exact_of_upper_lower (abelian_upper_infinite hκ)
      (group_lower om hθ _ (fun _ h => ⟨h.1,Or.inr h.2.invariant⟩) 2 Nat.prime_two
        (fun _ h _ => ⟨h.1,h.2.2⟩))
  · intro T hT
    obtain ⟨q,hq,hV⟩ := variety_prime T hT
    exact exact_of_upper_lower (metric_upper_infinite hκ T)
      (group_lower om hθ _ (fun _ h => ⟨h.1,Or.inl h.2.1⟩) q hq
        (fun G h he => ⟨h.1,h.2.1,hV G.X h.2.2 he⟩))
  · intro p hp
    exact exact_of_upper_lower (banach_upper_infinite hκ p) (banach_lower om hθ hκ hp)

theorem none_universal {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ) (h : ExactLists κ) :
    Negative κ := by
  obtain ⟨a,b,c,d,e⟩ := h
  have hlt := (one_lt_aleph0.trans_le hκ).trans (cantor κ)
  exact ⟨no_single a hlt, no_single b hlt, no_single c hlt,
    fun T hT => no_single (d T hT) hlt, fun p hp => no_single (e p hp) hlt⟩

theorem ground (h : GCH.{u}) : Positive fixedK.{u} :=
  positives fixedK_uncountable (fixedK_powerlt h)

theorem extension_conclusions
    (om : Omission fixedK.{u} fixedTheta) :
    Negative fixedK.{u} ∧ ExactLists fixedK.{u} := by
  have h := exact_lists fixedK_uncountable.le theta_lt.le om
  exact ⟨none_universal fixedK_uncountable.le h,h⟩

/-- The ordinary implications and the unconditional endpoint. -/
theorem fixed_cardinal_reduction :
    (GCH.{u} → Positive fixedK.{u}) ∧
    (Omission fixedK.{u} fixedTheta →
      Negative fixedK.{u} ∧ ExactLists fixedK.{u}) ∧
    ∀ κ : Cardinal.{u}, ℵ₀ ≤ κ →
    ∃ (H : Type u) (_ : NormedAddCommGroup H) (_ : NormedSpace ℝ H),
      CompleteSpace H ∧ (∃ S : Set H, Dense S ∧ #↥S ≤ κ) ∧ RealClarkson 2 H ∧
      ∀ (G : Type u) [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G],
        (∃ S : Set G, Dense S ∧ #↥S ≤ κ) → RealClarkson 2 G → Nonempty (G →ₗᵢ[ℝ] H) :=
  ⟨ground, extension_conclusions, fun _ hk => hilbert_host hk⟩

end FixedCardinal
