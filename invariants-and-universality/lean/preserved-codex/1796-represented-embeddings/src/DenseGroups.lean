import Upper
import TemplateCard
import TemplateHost

/-!
# The internal group lists for every infinite weight

For each presentation of a dense subgroup use a single group of units
of its left completion. The variety is preserved and the weight does
not increase past the bound.
-/

namespace FixedCardinal
open Cardinal Topology
open InvariantsUniversality.FamilyLeftCompletion InvariantsUniversality.ModelHistory
universe u

theorem metric_upper_infinite {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ) (T : Set GroupIdentity) :
    Upper (metricClass κ T) TGroup.Receives (2 ^ κ) := by
  let J := {B : GaugeTemplate κ.ord.ToType OneGaugeIndex.{u} //
    @SatisfiesGroupIdentities B.carrier B.group T}
  choose H hH h using fun j : J => template_host hκ T j.val j.property
  refine ⟨J, H, (mk_subtype_le _).trans (templates_le hκ), hH, ?_⟩
  rintro G ⟨hw, hm, ht⟩
  obtain ⟨m, heq, hl⟩ := birkhoff_kakutani G.X
  let _ : MetricSpace G.X := m.replaceTopology heq.symm
  obtain ⟨D,hd,hD⟩ := weightBound_small_denseSubgroup hκ hw
  let Q : GaugeFamily G.X OneGaugeIndex.{u} := oneMetricGauge G.X
  have hQl : ∀ i a x y, Q.d i (a*x) (a*y) = Q.d i x y := fun _ => hl
  have hQtop := (oneMetricGauge_inducing G.X : IsInducing
    (fun (x : G.X) (i : OneGaugeIndex.{u}) => gaugeCoordinate Q i x))
  obtain ⟨B,c,hc,he⟩ := GaugeTemplate.exists_gaugedCode_surj Q hQl hQtop D
    (hD.trans_eq (mk_ord_toType κ).symm)
  have hLawD := groupIdentities_of_injective D.subtype Subtype.val_injective ht
  have hLawB : @SatisfiesGroupIdentities B.carrier B.group T := by
    let _ := B.group
    exact groupIdentities_of_surjective c hc hLawD
  let j : J := ⟨B, hLawB⟩
  exact ⟨j, h j G.X hl D hd c he⟩

theorem all_metric_upper_infinite {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ) :
    Upper (allMetricClass κ) TGroup.Receives (2 ^ κ) := by
  have hall : allMetricClass κ = metricClass κ ∅ := by
    funext G
    apply propext
    simp [allMetricClass, metricClass, SatisfiesGroupIdentities]
  rw [hall]
  exact metric_upper_infinite hκ ∅

theorem metric_abelian_upper_infinite {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ) :
    Upper (metricAbelianClass κ) TGroup.Receives (2 ^ κ) := by
  have hab : metricAbelianClass κ = metricClass κ abelianLaw := by
    funext G
    apply propext
    simp only [metricAbelianClass, metricClass, TGroup.Abelian, abelianLaw_iff]
  rw [hab]
  exact metric_upper_infinite hκ abelianLaw

theorem abelian_upper_infinite {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ) :
    Upper (abelianClass κ) TGroup.Receives (2 ^ κ) := by
  obtain ⟨I,H,hI,hH,h⟩ := metric_abelian_upper_infinite hκ
  let J := κ.ord.ToType
  let K (j : J → I) : TGroup := { X := ∀ i : J, (H (j i)).X }
  refine ⟨J → I,K,?_, ?_, ?_⟩
  · rw [mk_arrow, lift_id, lift_id, show #J = κ from mk_ord_toType κ]
    refine (power_le_power_right hI).trans_eq ?_
    rw [← power_mul, Cardinal.mul_eq_self hκ]
  · intro j
    exact ⟨weightBound_pi (X := fun i : J => (H (j i)).X) hκ (mk_ord_toType κ).le
      (fun i => (hH (j i)).1),
      fun x y => funext fun i => (hH (j i)).2.2 (x i) (y i)⟩
  · intro G hG
    obtain ⟨Y,hY,f,hf⟩ := abelian_factors_indexed hκ G hG
    choose j hj using fun i => h (Y i) (hY i)
    have he (i : J) : ∃ e : (Y i).X →* (H (j i)).X, IsEmbedding e := hj i
    choose e he using he
    exact ⟨j, (MonoidHom.piMap e).comp f, (IsEmbedding.piMap (f := fun i => e i) he).comp hf⟩

end FixedCardinal
