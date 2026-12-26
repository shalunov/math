import IU822FairExtension
import IU822FairWeights

/-!
Existence of the internal fair-coin probability used in Lemma 8.2.2.
The graph is defined on the model's least cylinder σ-algebra. Both the
partial sums and the witnesses for the cylinder formula range over the
model, including all its natural indices.
-/
namespace IU822Internal
open FirstOrder FirstOrder.Language DiagProb Budget Fair
universe u

theorem zf_ad_fairCoin_exists {M : Type u} [Nonempty M] [L.Structure M]
    (h : M ⊨ zf) (had : internalAD M) : ∃ μ : M, fairCoin μ := by
  have hc := finite_content h
  obtain ⟨μ,D,C,hD,hg,he⟩ := coin_graph h
  have hzero : ∀ o, zero o → app μ o o := fun o ho =>
    (he o o (zf_borel_empty h ho)).mpr (hc.zero_value ho)
  have hseries : countablyAdditive μ D := by
    refine graph_series h hD hg he ?_ ?_ hzero
    · intro X Y U hx hy hu hd
      exact hc.split (regular_borel h had hc hx) (regular_borel h had hc hy) hu hd
    · intro F U hf hu
      refine hc.limit had hf ?_ hu
      obtain ⟨_,_,gf⟩ := hf
      exact fun _ X _ ha => (hD.2 X).mp (app_typed gf ha).2
  have hnorm : normalized μ := by
    obtain ⟨B,hB⟩ := zf_binaryCarrier h
    have hb := zf_borel_full h hB
    obtain ⟨v,hv,_⟩ := coin_exists h B
    refine ⟨B,v,(0 : Num h).val,(1 : Num h).val,hB,(he B v hb).mpr hv,
      Num.is_zero h,(0 : Num h).is_next,?_,hzero _ (Num.is_zero h)⟩
    exact hv.rat hb.1 (1 : Q h) (hc.wt_below (wt_full h hB))
  refine ⟨μ,⟨D,C,hD,hg,?_,hnorm,hseries⟩,?_⟩
  · intro X v hx hv
    have hb := (hD.2 X).mp hx
    exact ((he X v hb).mp hv).unit h hb.1
  · intro r n hr hn
    obtain ⟨A,hA,_,hb,_,_⟩ := zf_cylinder_clopen h hr hn
    obtain ⟨d,hd⟩ := twoPower_exists h hn
    obtain ⟨v,hv,_⟩ := coin_exists h A
    have hm := mass_cylinder h hr hn hA hd
    let q := ratOf h (hm.typed h).1
    exact ⟨A,v,(0 : Num h).val,(1 : Num h).val,d,hA,(he A v hb).mpr hv,
      Num.is_zero h,(0 : Num h).is_next,hd,hv.rat hb.1 q (hc.wt_below (show wt A q from hm))⟩

end IU822Internal
