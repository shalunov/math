import IU891CoinProbability
import IU862FairUnique
import IU822FairExistence

/-! Keep the graph entry certificate while assembling the named §8.2.2
    content and series results. Descent and uniqueness then identify the
    given fair graph itself with this certified one. -/
open IU823FO (Model N S Real)
open IU.SmallTests (BorelSet NullBorel PositiveAt DisjointIn JoinSet)
open IU822Internal IU822Internal.DiagProb IU822Internal.Fair
open IU862.Native.Bridge
open IU821FO (pow pow_pos)
noncomputable section
namespace IU891.Timed.NullTransfer
universe u
attribute [local instance] IU891.Timed.structureOf
set_option autoImplicit false
set_option maxHeartbeats 3600000
set_option maxRecDepth 5500
variable {M : Model.{u}} {X Y U O a b c d f s t r w x y μ ν : M.obj}
variable {n i j k l m : N M}

section
open FirstOrder FirstOrder.Language IU822Internal.Budget
variable {V : Type u} [L.Structure V]

theorem certified (h : V ⊨ IU822Internal.zf) (ad : internalAD V) :
    ∃ g : V, fairCoin g ∧ ∀ E v, borel E → (app g E v ↔ coinValue E v) := by
  obtain ⟨g,D,C,hd,hg,read⟩ := coin_graph h
  have content := finite_content h
  have empty (o : V) (ho : zero o) : app g o o :=
    (read _ _ (zf_borel_empty h ho)).mpr (content.zero_value ho)
  have series : countablyAdditive g D := by
    apply graph_series h hd hg read _ _ empty
    · intro A B W ha hb join dis
      exact content.split (regular_borel h ad content ha) (regular_borel h ad content hb) join dis
    · intro F W hg' join
      apply content.limit ad hg' _ join
      obtain ⟨_,_,graphF⟩ := hg'
      exact fun _ E _ ev => (hd.2 E).mp (app_typed graphF ev).2
  have norm : normalized g := by
    obtain ⟨B,full⟩ := zf_binaryCarrier h
    have b := zf_borel_full h full
    obtain ⟨v,hv,_⟩ := coin_exists h B
    exact ⟨B,v,_,_,full,(read B v b).mpr hv,Num.is_zero h,(0 : Num h).is_next,
      hv.rat b.1 1 (content.wt_below (wt_full h full)),empty _ (Num.is_zero h)⟩
  refine ⟨g,⟨⟨D,C,hd,hg,?_,norm,series⟩,?_⟩,read⟩
  · intro E v he ev
    have b := (hd.2 E).mp he
    exact ((read _ _ b).mp ev).unit h b.1
  · intro r i hr hi
    obtain ⟨A,cyl,_,b,_,_⟩ := zf_cylinder_clopen h hr hi
    obtain ⟨d,hd'⟩ := twoPower_exists h hi
    obtain ⟨v,hv,_⟩ := coin_exists h A
    have m := mass_cylinder h hr hi cyl hd'
    let q := ratOf h (m.typed h).1
    exact ⟨A,v,_,_,d,cyl,(read A v b).mpr hv,Num.is_zero h,(0 : Num h).is_next,hd',
      hv.rat b.1 q (content.wt_below (show wt A q from m))⟩
end

theorem identify (hm : fairCoin μ) (hn : fairCoin ν) : μ = ν := by
  obtain ⟨p,hp,ep⟩ := descend_probability hm.1
  obtain ⟨q,hq,eq⟩ := descend_probability hn.1
  have a : NativeFair M p := ⟨hp,ep.symm ▸ hm⟩
  have b : NativeFair M q := ⟨hq,eq.symm ▸ hn⟩
  obtain rfl := native_fair_unique a b
  exact ep.symm.trans eq

theorem entry (ad : IU823FO.AD M) (hm : fairCoin μ) (h : BorelSet X (bits M) M.omega)
    (v : M.obj) : app μ X v ↔ coinValue X v := by
  obtain ⟨g,hg,e⟩ := certified (native_zf M) (native_internal_ad ad)
  rw [identify hm hg]
  exact e _ _ ((borel_iff (graph_cantor M)).mpr h)

theorem null_open (ad : IU823FO.AD M) (hm : fairCoin μ)
    (he : NullBorel μ X (bits M) M.omega)
    {q : Q (native_zf M)} (pos : 0 < q) : coverQ X q := by
  obtain ⟨b,v,g,empty⟩ := he
  have c := (entry ad hm b v).mp (app_get.mpr g)
  by_contra fail
  obtain ⟨p,_,hp⟩ := (c.read (0 : Q (native_zf M))).mpr (below_iff.mpr ⟨q,pos,fail⟩)
  exact empty p hp

end IU891.Timed.NullTransfer
