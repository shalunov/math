import RelaySeedFactorMapNative
import StemLift

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 14000000

open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2 IU13B1.Large

namespace IU13B2.Dyadic.InternalTree.Loom

open IU13B2.Dyadic.StemCode

variable {V M : ZFCModel.{0}}

theorem actual_relative_local_seed_pull_image (inc : Inclusion V M)
    {D D' A p f g : V.obj}
    (pm : V.Map p D' D) (fm : V.Map f D A) (gm : V.Map g D' A)
    (pull : SeedPullFunc V p f g) :
    SeedPullFunc M (inc.j p) (inc.j f) (inc.j g) := by
  intro x y
  constructor
  · intro h
    have a := pair_domain (lift_map inc gm) h
    obtain ⟨x',_,rfl⟩ := (inc.members _ _).mp a.1
    obtain ⟨y',_,rfl⟩ := (inc.members _ _).mp a.2
    obtain ⟨d,p,f⟩ := (pull _ _).mp ((inc.graph _ _ _).mp h)
    exact ⟨inc.j d,(inc.graph _ _ _).mpr p,(inc.graph _ _ _).mpr f⟩
  · rintro ⟨d,p,f⟩
    have a := pair_domain (lift_map inc pm) p
    have b := pair_domain (lift_map inc fm) f
    obtain ⟨x',_,rfl⟩ := (inc.members _ _).mp a.1
    obtain ⟨d',_,rfl⟩ := (inc.members _ _).mp a.2
    obtain ⟨y',_,rfl⟩ := (inc.members _ _).mp b.2
    exact (inc.graph _ _ _).mpr ((pull _ _).mpr
      ⟨d',(inc.graph _ _ _).mp p,(inc.graph _ _ _).mp f⟩)

/-- A witness pullback can be made in the predecessor's actual stock and read
ambiently. No claim that every ambient function is in that predecessor. -/
theorem actual_relative_local_seed_pull (inc : Inclusion V M)
    {D D' F F' A H H' T T' q q' p : V.obj}
    (I : ExactSeedQuotient V D F A H T q)
    (I' : ExactSeedQuotient V D' F' A H' T' q')
    (pm : V.Map p D' D) :
    ∀ f, M.mem f (inc.j H) → ∃ g, M.mem g (inc.j H') ∧ SeedPullFunc M (inc.j p) f g := by
  intro f hf
  obtain ⟨f',hf',rfl⟩ := (inc.members _ _).mp hf
  have fm := (I.stock _).mp hf'
  obtain ⟨g',gm,pull⟩ := actual_seed_pull_function pm fm
  exact ⟨inc.j g',(inc.mem _ _).mpr ((I'.stock _).mpr gm),
    actual_relative_local_seed_pull_image inc pm fm gm pull⟩

end IU13B2.Dyadic.InternalTree.Loom
