import IU13BNativeMSOriginalPowerLift
import IU13BNativeMSOrdinalFactorRecord
import IU13BNativeMSFactorLift

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 12000000

open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU11121.Forcing IU11121.Extension IU13B.ModelBT.Wadge.Projective
open IU13B2.Dyadic.InternalTree.Loom
namespace IU13B1.Large
variable {M E : ZFCModel.{0}}

/-- The original factor graph itself is the receiving factor, not merely
isomorphic to it. The checked readback of all original representatives
fixes the entire ordinal domain, and genuine receiving projection
measures handle new representative functions. -/
theorem native_given_factor_is_literal_check (e : Inclusion M E)
    {B B' U U' α F F' T T' L L' p j : M.obj}
    {ν ν' X X' R R' : E.obj}
    (lo : OrdPowerPresentation M B U α F T L)
    (hi : OrdPowerPresentation M B' U' α F' T' L')
    (pm : M.Map p B' B)
    (old : NativeOrdinalFactorRecord M B' T T' L L' p j)
    (low : OrdPowerPresentation E (e.j B) ν (e.j α) X (e.j T) R)
    (high : OrdPowerPresentation E (e.j B') ν' (e.j α) X' (e.j T') R')
    (read₀ : ∀ f, M.mem f F → E.app R (e.j f) = e.j (M.app L f))
    (read₁ : ∀ f, M.mem f F' → E.app R' (e.j f) = e.j (M.app L' f))
    (meas : MeasuresBy E (e.j B') (e.j B) ν' ν (e.j p))
    (fil : PowerFilter E (e.j B) ν) (fil' : PowerFilter E (e.j B') ν')
    (sc : ∀ D, E.mem D ν → E.sub D (e.j B))
    (sc' : ∀ D, E.mem D ν' → E.sub D (e.j B')) :
    NativeOrdinalFactorRecord E (e.j B') (e.j T) (e.j T') R R' (e.j p) (e.j j) := by
  obtain ⟨J,Jm,Jread,Jlt⟩ := ordinal_power_factor low high (map_image e pm) meas fil fil' sc sc'
  have oread (f h : M.obj) (fF : M.mem f F) (hF : M.mem h F')
      (pull : PullFunction M B' p f h) :
      M.app j (M.app L f) = M.app L' h :=
    map_at old.1 (old.2.1 _ _ _ _ (lo.rank.2 _ fF).2 (hi.rank.2 _ hF).2 pull)
  have same := ordinal_factor_maps_are_preserved e lo.maps hi.maps lo.rank lo.onto pm old.1
    low.maps high.maps read₀ read₁ oread Jread
  have eJ := model_word_eq_of_eval Jm (map_image e old.1) same
  rw [←eJ]
  refine ⟨Jm,?_,?_⟩
  · intro f h a b fa hb pull
    have fF := (pair_domain low.rank fa).1
    have hF := (pair_domain high.rank hb).1
    have res := Jread _ _ fF hF pull
    rw [map_at low.rank fa,map_at high.rank hb] at res
    exact res ▸ (Jm.2 _ (pair_domain low.rank fa).2).2
  · intro a b x y ax by'
    have cmp := Jlt _ _ (pair_domain Jm ax).1 (pair_domain Jm by').1
    rwa [map_at Jm ax,map_at Jm by'] at cmp

/-- The same original graph is valid for every receiving measure lift,
with literal check-image supports and no restricted subset language. -/
theorem native_given_factor_check_of_support_lifts (e : Inclusion M E)
    {B B' U U' α F F' T T' L L' p j : M.obj}
    {ν ν' X X' R R' : E.obj}
    (lo : OrdPowerPresentation M B U α F T L)
    (hi : OrdPowerPresentation M B' U' α F' T' L')
    (pm : M.Map p B' B) (old : NativeOrdinalFactorRecord M B' T T' L L' p j)
    (low : OrdPowerPresentation E (e.j B) ν (e.j α) X (e.j T) R)
    (high : OrdPowerPresentation E (e.j B') ν' (e.j α) X' (e.j T') R')
    (read₀ : ∀ f, M.mem f F → E.app R (e.j f) = e.j (M.app L f))
    (read₁ : ∀ f, M.mem f F' → E.app R' (e.j f) = e.j (M.app L' f))
    (meas : MeasuresBy M B' B U' U p)
    (oldfil' : PowerFilter M B' U') (oldscope' : ∀ D, M.mem D U' → M.sub D B')
    (lift : NativeSupportLift e B U ν) (lift' : NativeSupportLift e B' U' ν')
    (fil : PowerFilter E (e.j B) ν) (fil' : PowerFilter E (e.j B') ν') :
    NativeOrdinalFactorRecord E (e.j B') (e.j T) (e.j T') R R' (e.j p) (e.j j) :=
  native_given_factor_is_literal_check e lo hi pm old low high read₀ read₁
    (native_support_lift_pushforward e pm meas oldfil' oldscope' lift' lift)
    fil fil' (fun D d => ((lift D).mp d).1) (fun D d => ((lift' D).mp d).1)

end IU13B1.Large
