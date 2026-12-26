import Squares843
open IU844
open IU842 (G mass law prob rep allY leM)
noncomputable section
namespace IU843FO
universe u
variable {M : IU823FO.Model.{u}} {c f g coin m q p Y τ : M.obj}
set_option maxRecDepth 6000
set_option maxHeartbeats 2400000

theorem transport_raw (Q : QuotIso M.omega (C M) c Y p f g q) (hm : Coin M m)
    (link : CoinLink M m c f coin) (raw : NoRawHit M m q τ) :
    RawZero M.omega c coin p τ := by
  intro T ht
  obtain ⟨F,hF,iff⟩ := test_pull Q.toCantorIso hm link ht
  obtain ⟨Z,_,mz,ok⟩ := raw F hF
  obtain ⟨E,me,cover⟩ := link.2.2 Z mz
  refine ⟨E,me,?_⟩
  intro r rc re
  obtain ⟨x,rx⟩ := Q.enc.1.total rc
  have xr := (Q.inv _ _).2 rx
  obtain ⟨K,J,hk,kj,tj⟩ := ok x (Q.dec.1.domain xr) (fun xz => re (cover _ _ xr xz))
  obtain ⟨X,px⟩ := (host M).preimage Q.enc.1 K
  refine ⟨X,?_,J,Q.image px (fun y hy => ((hk y).1 hy).1) kj,M.empty,tj,M.empty_spec⟩
  intro t
  constructor
  · intro tx
    obtain ⟨y,yk,ty⟩ := (px _).1 tx
    exact ⟨Q.enc.1.domain ty,(iff x y r t xr ((Q.inv _ _).2 ty)).mp
      (fun i U iu => (edge842 _ _ _).mpr (((hk y).1 yk).2 i U iu))⟩
  · rintro ⟨tc,all⟩
    obtain ⟨y,ty⟩ := Q.enc.1.total tc
    have a := (iff x y r t xr ((Q.inv _ _).2 ty)).mpr all
    exact (px _).2 ⟨y,(hk y).2 ⟨Q.enc.2 _ _ tc ty,
      fun i U iu => (edge842 _ _ _).mp (a i U iu)⟩,ty⟩

theorem positive_part (ad : IU823FO.AD M) (hm : Coin M m)
    (hq : Maps M (C M) Y q) (hc : IU842.ontoCount M.omega Y q)
    (pr : prob M.empty M.omega (allY Y) Y τ) (raw : NoRawHit M m q τ) :
    ∃ n, rep M.empty M.omega (C M) Y q n ∧ leM n τ ∧ ¬ G n Y M.empty := by
  let zf := host M
  let hw := sameOmega M
  let Lk := bridge M
  obtain ⟨d,hd⟩ := zf.doubleRun hw
  have det : IU844.AD M.omega := ad844 Lk hd (sameAD ad)
  obtain ⟨o,so,no⟩ := hw.1.2 M.empty M.infinity.1.1
  obtain ⟨b,sb,_⟩ := hw.1.2 o no
  obtain ⟨c,cb⟩ := zf.mapsSpace M.omega b
  have cantor : Cantor M.omega c := ⟨b,⟨M.empty,o,M.empty_spec,so,sb⟩,cb⟩
  obtain ⟨X,f,g,iso⟩ := Lk.iso cantor
  have ex : X = C M := zf.ext X (C M) fun x => (iso.power x).trans (M.power_spec _ _).symm
  subst X
  obtain ⟨p,Q⟩ := quotient_iso Lk iso (maps844 hq) hc
  obtain ⟨coin,link⟩ := coin_link ad hm iso
  obtain ⟨n,rn,⟨a,na,ne⟩,bd⟩ :=
    IU844.printed_internal_positive_part_8_4_4 M.obj zf M.omega hw det c cantor coin link.1
      Y p Q.quotient τ (full_probability Lk pr) (transport_raw Q hm link raw)
  have r := return_rep Lk Q rn
  exact ⟨n,r,fun B x y nx ty => bd B x y (r.1.1.typed nx).1 nx ty,
    fun nz => Lk.nonempty.mp ne (r.1.1.unique na nz (.refl _))⟩

/-- The greatest represented part is the entire law, on every internal event. -/
theorem no_raw_hit_represents (ad : IU823FO.AD M) (hm : Coin M m)
    (hq : Maps M (C M) Y q) (hc : IU842.ontoCount M.omega Y q)
    (pr : prob M.empty M.omega (allY Y) Y τ) (raw : NoRawHit M m q τ) :
    rep M.empty M.omega (C M) Y q τ := by
  rcases singular_or_rep ad hq hc pr raw with r|⟨ν,pν,rawν,sing⟩
  · exact r
  obtain ⟨n,rn,bd,ne⟩ := positive_part ad hm hq hc pν rawν
  exact False.elim (ne (sing n rn bd))
end IU843FO
