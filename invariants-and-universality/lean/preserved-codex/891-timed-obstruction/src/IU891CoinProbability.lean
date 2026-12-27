import IU891CoinCuts
import IU862GameAD

/-! The same graph of cuts satisfies ProbabilityOn, including arbitrary
    increasing sequences coded by the model. -/
open IU823FO (Model N S)
open IU.SmallTests
open IU822Internal IU822Internal.DiagProb
open IU862.Native.Bridge
noncomputable section
namespace IU891.Timed
universe u
attribute [local instance] structureOf
set_option autoImplicit false
set_option maxHeartbeats 3600000
set_option maxRecDepth 5500
variable {M : Model.{u}} {a b c d f g s t r x y n i j k l μ : M.obj}

open IU862.Native.Arithmetic

theorem lower_iff (i j d : N M) :
    ratioLT i.v j.v (1 : N M).v d.v ↔ times i d < j := by
  constructor
  · rintro ⟨x,y,h,l,e⟩
    rw [(mul_iff i d).mp h,(mul_iff 1 j).mp l,one_mul] at e
    exact e
  · exact fun h => ⟨_,j.v,(mul_iff i d).mpr rfl,(mul_iff 1 j).mpr (by rw [one_mul]),h⟩

theorem positive_iff : PositiveAt μ a i j ↔ ∃ v, app μ a v ∧ app v i j :=
  exists_congr fun _ => and_congr app_get.symm app_get.symm

theorem as_probability (hc : CantorSpace c M.omega) (hm : borelProbability μ) :
    Probability μ c M.omega := by
  have h := hm
  obtain ⟨D,Y,hd,hg,_,⟨C,v,o,t,e,m,hz,ht,r,h₀⟩,_⟩ := h
  obtain rfl := zero_iff.mp hz
  obtain rfl := succ_iff.mp ht
  rw [M.ext C c (fun x => (e x).trans (binary_mem hc x).symm)] at m
  refine ⟨D,borels hc hd,(map_iff.mpr (graph_iff.mp hg)).1,?_,?_,?_,?_,?_⟩
  · exact fun _ _ g => unit_cut (Maximal.cut_of_value hm (app_get.mpr g))
  · intro u w z g
    obtain rfl := zero_iff.mp (show zero u from z)
    rw [Maximal.measure_unique hm (app_get.mpr g) h₀]
    exact M.empty_spec
  · intro i j g lt
    refine ⟨v,app_get.mp m,app_get.mp ((r.2.2 _ _ (rat_iff.mpr g)).mpr ?_)⟩
    apply (lower_iff ⟨i,g.1⟩ ⟨j,g.2.1⟩ 1).mpr
    rw [mul_one]
    exact lt
  · intro a b t r m n g f hd hu h
    exact sum_cut (CoinLimits.split (native_zf M) hm (app_get.mpr g) (app_get.mpr f)
      hd hu (app_get.mpr h))
  · intro f t i j hf hi u _
    rw [positive_iff,CoinLimits.continuity (native_zf M) hm (seq_map.mpr hf)
      (fun _ a _ g => (hd.2 _).mp (hf.range (app_get.mp g)))
      (fun k _ _ _ _ l g v => hi _ _ _ _ ((l k).mpr (.inr rfl)) (app_get.mp g) (app_get.mp v))
      (seq_union.mpr u)]
    refine exists_congr fun k => exists_congr fun a => ⟨?_,?_⟩
    · exact fun e => ⟨app_get.mp e.2.1,positive_iff.mpr e.2.2⟩
    · exact fun e => ⟨nat_iff.mpr (hf.1.domain e.1),app_get.mpr e.1,positive_iff.mp e.2⟩

theorem fair_law (ad : IU823FO.AD M) :
    ∃ μ : M.obj, fairCoin μ ∧ Probability μ (bits M) M.omega := by
  let _ : Nonempty M.obj := ⟨M.empty⟩
  obtain ⟨μ,h⟩ := zf_ad_fairCoin_exists (native_zf M) (native_internal_ad ad)
  exact ⟨μ,h,as_probability (graph_cantor M) h.1⟩

end IU891.Timed
