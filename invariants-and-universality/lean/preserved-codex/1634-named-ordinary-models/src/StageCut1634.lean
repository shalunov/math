import SignedOrder1634

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000
noncomputable section
namespace IU1634.Internal
open IUActualGroundForcing ZFSet MixedBV.Ground MixedBV.Ground.Relative
universe u
variable {M l : ZFSet.{u}}

variable (B : Ground M l) {a b c t i j q d e r p f g u J F X A D O H : ZFSet.{u}}
    {P : Plain M a b c} {C : Comparison P O H} (v : Levels M l a b c t) (s : SignedStage C X F J)

theorem Before.cut (M i r : ZFSet.{u}) : Before M i (Trunc M i r) :=
  fun _ jm _ xm t => ((trunc_mem jm xm).mp t).2

theorem Before.earlier (h : Before M i r) : EarlierData M i (GData q d e r) := by
  intro _ _ _ _ _ _ _ _ k
  obtain ⟨rfl,rfl,rfl,rfl⟩ := data_inj (partsG_eq k)
  exact h

include B in
theorem GView.before (h : GView C q d e r) (m : EarlierData M i (GData q d e r)) :
    Before M i r := m _ h.base_mem _ h.dom _ h.edges _ h.entries.1 (h.pieces B)

include B in
theorem Support.shrink (h : Support M c b a r) (am : a ∈ M) (um : u ∈ M) (k : u ⊆ r) :
    Support M c b a u := by
  obtain ⟨x,w,l⟩ := h.2.2
  refine ⟨um,fun _ m => h.2.1 (k m),x,w,?_⟩
  obtain ⟨F,m,t⟩ := l
  exact B.compose um (B.transitive am w) (B.below_sub um h.1 k) ⟨_,m,t⟩

theorem trunc_trunc (o : OrdinalSet c) (a : i ∈ c) (l : j ∈ i) :
    Trunc M j (Trunc M i r) = Trunc M j r := by
  apply ZFSet.ext
  intro z
  constructor
  · exact fun e => trunc_mono M j (trunc_cut M i r).1 e
  intro m
  obtain ⟨u,x,xm,y,ym,rfl,t⟩ := mem_sep.mp m
  exact (trunc_mem xm ym).mpr ⟨(trunc_mem xm ym).mpr ⟨u,o.2.1 _ a _ l _ t⟩,t⟩

include B v in
theorem GView.front (h : GView C q d e r) (ic : i ∈ c) :
    GView C q d e (Trunc M i r) := by
  have m := h.entries.shrink B v.first.1 (trunc_in B (B.transitive v.third.1 ic) h.entries.1)
    (trunc_cut M i r).1
  have u := (passes_iff B h.base_mem h.dom h.edges h.entries).mp h.law
  refine ⟨h.base,h.dom,h.edges,h.graph,m,(passes_iff B h.base_mem h.dom h.edges m).mpr ?_⟩
  intro j jm A am t
  obtain ⟨a,l⟩ := (trunc_mem jm am).mp t
  rw [show Front M j q d e (Trunc M i r) = Front M j q d e r by
    unfold Front; rw [trunc_trunc v.third.2.1.2.1.1 ic l]]
  exact ⟨(u _ jm _ am a).1,fun _ dm b => (u _ jm _ am a).2 _ dm ((trunc_mem jm dm).mp b).1⟩

end IU1634.Internal
