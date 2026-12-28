import IU13BNativeMSReceivingRankHeights

namespace IU13B1.NativeProjection
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU13B.ModelBT.Wadge IU13B.ModelBT.Wadge.Projective
open IU13B2.Dyadic.StemCode IU13B2.Dyadic.InternalTree.Loom
open IU13B1.Large
variable {M E : ZFCModel.{0}}

theorem actual_original_numeric_factor_in_receiving_model
    (e : Inclusion M E)
    {κ J F d π i q T H θ Ω Project DomProj DomEdge VE : M.obj}
    (b : WeakRankBankOnOriginal M κ J F d π i q T H θ Ω)
    (em : M.Map b.edge DomEdge VE)
    (dom : ∀ j k, M.mem j M.omega → M.mem k M.omega →
      EarlierWeakCandidate M (M.app b.numeral j) (M.app b.numeral k) →
      M.mem (M.ordered j k) DomProj)
    (pr : ∀ j k, M.mem (M.ordered j k) DomProj → M.mem (M.ordered j k) DomEdge →
      ∀ F T L F' T' L',
      M.app b.op (M.app b.numeral j) = M.ordered F (M.ordered T L) →
      M.app b.op (M.app b.numeral k) = M.ordered F' (M.ordered T' L') →
      let p := M.app Project (M.ordered j k)
      let Y := M.app b.label (M.app b.numeral k)
      M.Map p Y (M.app b.label (M.app b.numeral j)) ∧
      (∀ h, M.mem h Y → M.sub (M.app p h) h) ∧
      MeasuresBy M Y (M.app b.label (M.app b.numeral j))
        (M.app b.mass (M.app b.numeral k)) (M.app b.mass (M.app b.numeral j)) p ∧
      NativeOrdinalFactorRecord M Y T T' L L' p (M.app b.edge (M.ordered j k)))
    (ofil : ∀ s, M.mem s b.keys → PowerFilter M (M.app b.label s) (M.app b.mass s))
    {Pack Mass : E.obj}
    (new : ∀ s F T L, M.mem s b.keys → M.app b.op s = M.ordered F (M.ordered T L) →
      ∃ F' L', E.app Pack (e.j s) = E.ordered F' (E.ordered (e.j T) L') ∧
        OrdPowerPresentation E (e.j (M.app b.label s)) (E.app Mass (e.j s)) (e.j θ) F' (e.j T) L' ∧
        ∀ f, M.mem f F → E.app L' (e.j f) = e.j (M.app L f))
    (lift : ∀ s, M.mem s b.keys → NativeSupportLift e (M.app b.label s)
      (M.app b.mass s) (E.app Mass (e.j s)))
    (fil : ∀ s, M.mem s b.keys → PowerFilter E (e.j (M.app b.label s)) (E.app Mass (e.j s))) :
    ∀ a k s t r f D T L D' T' L', E.atPair (e.j b.numeral) a s → E.atPair (e.j b.numeral) k t →
      r = E.ordered a k → E.atPair (e.j b.edge) r f →
      E.app Pack s = E.ordered D (E.ordered T L) → E.app Pack t = E.ordered D' (E.ordered T' L') →
      EarlierWeakCandidate E s t ∧ ∃ p,
        E.Map p (E.app (e.j b.label) t) (E.app (e.j b.label) s) ∧
        (∀ h, E.mem h (E.app (e.j b.label) t) → E.sub (E.app p h) h) ∧
        MeasuresBy E (E.app (e.j b.label) t) (E.app (e.j b.label) s) (E.app Mass t) (E.app Mass s) p ∧
        NativeOrdinalFactorRecord E (E.app (e.j b.label) t) T T' L L' p f := by
  intro a k s t r f D T L D' T' L' p₀ p₁ er ef eq₀ eq₁
  subst r
  have ai : E.mem a E.omega := e.natural ▸ (pair_domain (map_image e b.keyMap) p₀).1
  have ki : E.mem k E.omega := e.natural ▸ (pair_domain (map_image e b.keyMap) p₁).1
  obtain ⟨j,k₀,jf,jw,kw,aj,kj,fj,oldf⟩ :=
    actual_receiving_edge_has_original_graph_pair e em ai ki rfl ef
  subst a; subst k; subst f
  have ms := (b.keyMap.2 _ jw).1
  have mt := (b.keyMap.2 _ kw).1
  have es : s = e.j (M.app b.numeral j) :=
    ((map_at (map_image e b.keyMap) p₀).symm.trans (app_image e b.keyMap jw))
  have et : t = e.j (M.app b.numeral k₀) :=
    ((map_at (map_image e b.keyMap) p₁).symm.trans (app_image e b.keyMap kw))
  subst s
  subst t
  obtain ⟨F₀,T₀,L₀,_,rfl,h₀,o₀⟩ := b.ordinalPack _ ms
  obtain ⟨F₁,T₁,L₁,_,rfl,h₁,o₁⟩ := b.ordinalPack _ mt
  obtain ⟨newF₀,newL₀,s₀,n₀,r₀⟩ := new _ _ _ _ ms h₀
  obtain ⟨newF₁,newL₁,s₁,n₁,r₁⟩ := new _ _ _ _ mt h₁
  have ht₀ := (ordered_inj (M := E) ((ordered_inj (M := E) (s₀.symm.trans eq₀)).2)).1
  have hl₀ := (ordered_inj (M := E) ((ordered_inj (M := E) (s₀.symm.trans eq₀)).2)).2
  have ht₁ := (ordered_inj (M := E) ((ordered_inj (M := E) (s₁.symm.trans eq₁)).2)).1
  have hl₁ := (ordered_inj (M := E) ((ordered_inj (M := E) (s₁.symm.trans eq₁)).2)).2
  have earlier := (b.factors _ _ _ _ _ _ _ _ _ _ _ _
    (b.keyMap.2 _ jw).2 (b.keyMap.2 _ kw).2 rfl oldf h₀ h₁).1
  have edgeOld := (pair_domain em oldf).1
  obtain ⟨pm,sub,meas,p⟩ := pr _ _ (dom _ _ jw kw earlier) edgeOld _ _ _ _ _ _ h₀ h₁
  have oldp := (map_at em oldf) ▸ p
  have sc₀ := fun D h => b.scope _ D ms h
  have sc₁ := fun D h => b.scope _ D mt h
  have newp := native_given_factor_check_of_support_lifts e
    ((native_ordinal_power_record_exact sc₀).mp o₀) ((native_ordinal_power_record_exact sc₁).mp o₁)
    pm oldp n₀ n₁ r₀ r₁ meas (ofil _ mt) sc₁ (lift _ ms) (lift _ mt) (fil _ ms) (fil _ mt)
  have measure := native_support_lift_pushforward e pm meas (ofil _ mt) sc₁ (lift _ mt) (lift _ ms)
  rw [app_image e b.labelMap ms,app_image e b.labelMap mt]
  refine ⟨actual_earlier_candidate_is_check e earlier,_,map_image e pm,?_,measure,?_⟩
  · intro g gY
    obtain ⟨gOld,hOld,rfl⟩ := (e.members _ _).mp gY
    rw [app_image e pm hOld]
    exact sub_image e (sub _ hOld)
  · rw [←ht₀,←ht₁,←hl₀,←hl₁]
    exact newp

end IU13B1.NativeProjection
