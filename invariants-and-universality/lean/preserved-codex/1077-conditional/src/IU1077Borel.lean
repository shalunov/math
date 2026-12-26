import IU1077Lamps

set_option autoImplicit false
open scoped Classical Pointwise
namespace IU1077
noncomputable section
open Set Function InvariantsUniversality.RankCut

variable {G : Type} [Group G]

theorem membership_inj : Injective (membership (D := G)) := by
  intro H K h
  apply Subgroup.ext
  intro g
  simpa only [membership,decide_eq_true_eq] using Bool.eq_iff_iff.mp (congrFun h g)

theorem membership_closed : IsClosed (range (membership (D := G))) := by
  let A := {b : G → Bool | b 1 = true}
  let B (g h : G) := {b : G → Bool |
    b g = true → b h = true → b (g*h) = true}
  let C (g : G) := {b : G → Bool | b g = true → b g⁻¹ = true}
  have he : range (membership (D := G)) = A ∩ (⋂ g, ⋂ h, B g h) ∩ ⋂ g, C g := by
    ext b
    simp only [A,B,C,mem_inter_iff,mem_iInter,mem_ofPred_eq]
    constructor
    · rintro ⟨H,rfl⟩
      simp only [membership,decide_eq_true_eq]
      exact ⟨⟨H.one_mem, fun _ _ => H.mul_mem⟩, fun _ => H.inv_mem⟩
    rintro ⟨⟨ho,hm⟩,hi⟩
    let H : Subgroup G := {
      carrier := {g | b g = true}
      one_mem' := ho
      mul_mem' := fun {g h} => hm g h
      inv_mem' := fun {g} => hi g }
    refine ⟨H,?_⟩
    funext g
    exact Bool.eq_iff_iff.mpr (decide_eq_true_iff)
  rw [he]
  have ha : IsClosed A := isClosed_eq (continuous_apply 1) continuous_const
  refine (ha.inter (isClosed_iInter fun g => isClosed_iInter fun h => ?_)).inter
    (isClosed_iInter fun g => ?_)
  · let r (b : G → Bool) := (b g,b h,b (g*h))
    have hr : Continuous r := (continuous_apply g).prodMk
      ((continuous_apply h).prodMk (continuous_apply (g*h)))
    exact (isClosed_discrete {p : Bool × Bool × Bool |
      p.1 = true → p.2.1 = true → p.2.2 = true}).preimage hr
  · let r (b : G → Bool) := (b g,b g⁻¹)
    have hr : Continuous r := (continuous_apply g).prodMk (continuous_apply g⁻¹)
    exact (isClosed_discrete {p : Bool × Bool | p.1 = true → p.2 = true}).preimage hr

theorem subgroup_standard [Countable G] : StandardBorelSpace (Subgroup G) := by
  obtain ⟨t,hb,hp,hr,_⟩ := (membership_closed (G := G)).measurableSet.isClopenable'
  let τ := TopologicalSpace.induced (membership (D := G)) inferInstance
  have hc : Topology.IsClosedEmbedding (membership (D := G)) :=
    ⟨Topology.IsEmbedding.induced membership_inj,hr⟩
  refine ⟨τ,⟨?_⟩,hc.polishSpace⟩
  change MeasurableSpace.comap membership
    (inferInstance : MeasurableSpace (G → Bool)) = @borel (Subgroup G) τ
  rw [borel_comap]
  exact congrArg (MeasurableSpace.comap membership) hb.measurable_eq

theorem measurable_conjugation (g : G) :
    Measurable (fun H : Subgroup G => ConjAct.toConjAct g • H) := by
  apply measurable_comap_iff.mpr
  apply measurable_pi_iff.mpr
  intro x
  have he : (fun H : Subgroup G => membership (ConjAct.toConjAct g • H) x) =
      (fun H : Subgroup G => membership H ((ConjAct.toConjAct g)⁻¹ • x)) := by
    funext H
    apply Bool.eq_iff_iff.mpr
    simp only [membership,decide_eq_true_eq]
    exact Subgroup.mem_pointwise_smul_iff_inv_smul_mem
  exact he.symm ▸ membership_measurable _

theorem sigma_cber [Countable G] :
    BorelRel (sigmaRel G) ∧ ∀ H, {K | sigmaRel G H K}.Countable := by
  have := subgroup_standard (G := G)
  constructor
  · unfold BorelRel
    simp only [sigma_iff,ofPred_exists]
    exact MeasurableSet.iUnion fun g =>
      measurableSet_eq_fun ((measurable_conjugation g).comp measurable_snd) measurable_fst
  intro H
  exact (countable_range fun g : G => ConjAct.toConjAct g • H).mono
    fun K h => (sigma_iff K H).mp ((sigmaRel G).symm h)

end
end IU1077
