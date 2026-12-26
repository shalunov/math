import IU822Baire
import IU822Envelopes
import IU822Limits

namespace IU822Internal
open FirstOrder FirstOrder.Language Oracle StrategyCoding DiagProb Code IU822Internal.Maximal MeasureLimits OpenRead
universe u
variable {M : Type u} [L.Structure M]



theorem closeCode.exists_of (h : M ⊨ zf) {U : M}
    (hu : openCantor U) : ∃ t, closeCode U t := by
  obtain ⟨X,hX,hc⟩ := zf_borel_complement h (hu.borel h)
  have hcl : closedCantor X := by
    refine ⟨hX.1,fun r hr hmiss => ?_⟩
    have hru := Classical.byContradiction fun hn => hmiss ((hc r).mpr ⟨hr,hn⟩)
    obtain ⟨n,hn,hinside⟩ := hu.2 r hru
    exact ⟨n,hn,fun x hx ha he => ((hc x).mp he).2 (hinside x hx ha)⟩
  obtain ⟨t,ht⟩ := closed_code h hcl
  exact ⟨t,X,hc,ht⟩

theorem closeCode.unique (h : M ⊨ zf) {U V t : M} (hu : openCantor U) (hv : openCantor V)
    (h1 : closeCode U t) (h2 : closeCode V t) : U = V := by
  obtain ⟨X,hX,hcX⟩ := h1
  obtain ⟨Y,hY,hcY⟩ := h2
  have e := coded.unique h (show coded X t from hcX) (show coded Y t from hcY)
  subst Y
  apply zf_extensionality h
  intro r
  exact ⟨fun hr => Classical.byContradiction fun hn =>
    ((hX r).mp ((hY r).mpr ⟨hu.1 r hr,hn⟩)).2 hr,
    fun hr => Classical.byContradiction fun hn =>
    ((hY r).mp ((hX r).mpr ⟨hv.1 r hr,hn⟩)).2 hr⟩

theorem admissibleOpen.isOpen {μ F B k U : M}
    (ha : admissibleOpen μ F B k U) : openCantor U := by
  obtain ⟨_,_,_,_,hc⟩ := ha
  exact hc.1.1

theorem zf_openCandidates (h : M ⊨ zf) (μ F B : M) :
    ∃ R, ∀ k t, app R k t ↔ nat k ∧ ∃ U, admissibleOpen μ F B k U ∧ closeCode U t := by
  obtain ⟨w, hw⟩ := zf_omega h
  obtain ⟨C, hc⟩ := zf_binaryCarrier h
  obtain ⟨D, hd⟩ := zf_productBound h w C
  have hdef : (Set.univ : Set M).Definable₁ L {q | coverPair μ F B q} :=
    parameters (M := M) (n := 3) (k := 1)
      (dcoverPair (α := Fin 3 ⊕ Fin 1) (.inl 0) (.inl 1) (.inl 2) (.inr 0)) ![μ,F,B]
  obtain ⟨R, hR⟩ := zf_separation h D hdef
  refine ⟨R, fun k t => ⟨?_, ?_⟩⟩
  · rintro ⟨q, hqt, hm⟩
    obtain ⟨_, k', t', U, hq, hk, he⟩ := (hR q).mp hm
    obtain ⟨rfl, rfl⟩ := IU822Internal.orderedPair_inj hqt hq
    exact ⟨hk, U, he⟩
  · rintro ⟨hk, U, hu, ht⟩
    obtain ⟨q, hq⟩ := zf_orderedPair h k t
    have hbt : binary t := by obtain ⟨_,_,_,hbt,_⟩ := ht; exact hbt
    have hm := hd q k t ((hw.mem_iff k).mpr hk) ((hc t).mpr hbt) hq
    exact ⟨q, hq, (hR q).mpr ⟨hm, k, t, U, hq, hk, hu, ht⟩⟩

theorem ad_openEnvelopes (h : M ⊨ zf) (had : internalAD M) {μ F D B Y : M}
    (hm : borelProbability μ) (hf : sequenceIn F D)
    (hx : ∀ k X, nat k → app F k X → cantorSubset X)
    (hb : sequenceIn B Y) (hb' : ∀ k b, nat k → app B k b → unitCut b ∧ ¬zero b) :
    ∃ G Z, sequenceIn G Z ∧ ∀ k X b U, nat k → app F k X → app B k b → app G k U →
      lowCover μ X b U := by
  obtain ⟨R,hR⟩ := zf_openCandidates h μ F B
  have ht : ∀ k, nat k → ∃ t, binary t ∧ app R k t := by
    intro k hk
    obtain ⟨X,hfx⟩ := read hf hk
    obtain ⟨b,hbb⟩ := read hb hk
    obtain ⟨hbc,hbp⟩ := hb' k b hk hbb
    obtain ⟨U,hu⟩ := zf_lowCover h hm (hx k X hk hfx) hbc hbp
    obtain ⟨t,ht⟩ := closeCode.exists_of h hu.1.1
    refine ⟨t,?_,(hR k t).mpr ⟨hk,U,⟨X,b,hfx,hbb,hu⟩,ht⟩⟩
    obtain ⟨_,_,_,hbt,_⟩ := ht
    exact hbt
  obtain ⟨S,w,C,hw,hC,hg,hvalid⟩ := ad_realChoice h had ht
  obtain ⟨Z,hZ⟩ := zf_power h C
  have hd : (Set.univ : Set M).Definable₂ L {q | choiceIndex μ F B S q.1 q.2} :=
    parameters (M := M) (n := 4) (k := 2)
      (dchoiceIndex (α := Fin 4 ⊕ Fin 2) (.inl 0) (.inl 1) (.inl 2) (.inl 3) (.inr 0) (.inr 1))
      ![μ,F,B,S]
  have htotal : ∀ k, mem k w → ∃! U, coverChoice μ F B S k U := by
    intro k hk
    obtain ⟨t,hst,_⟩ := hg.2 k hk
    obtain ⟨_,U,hU,hc⟩ := (hR k t).mp (hvalid k t hst)
    refine ⟨U,⟨hU,t,hst,hc⟩,?_⟩
    rintro V ⟨hV,u,hu,hcu⟩
    have eq := app_unique hg hst hu
    subst u
    exact hcu.unique h hV.isOpen hU.isOpen hc
  have hy : ∀ k U, mem k w → coverChoice μ F B S k U → mem U Z := by
    intro k U _ hh
    exact (hZ U).mpr (fun r hr => (hC r).mpr (hh.1.isOpen.1 r hr))
  obtain ⟨G,gG,eG⟩ := CodeChoice.replaceGraph h w Z (coverChoice μ F B S) hd htotal hy
  refine ⟨G,Z,⟨w,hw,gG⟩,?_⟩
  intro k X b U hk hX hbk hU
  obtain ⟨X',b',hX',hb'',hl⟩ := ((eG k U ((hw.mem_iff _).mpr hk)).mp hU).1
  obtain ⟨_,_,gf⟩ := hf
  obtain ⟨_,_,gb⟩ := hb
  exact app_unique gf hX' hX ▸ app_unique gb hb'' hbk ▸ hl

theorem open_inter (h : M ⊨ zf) {U V : M} (hu : openCantor U) (hv : openCantor V) :
    ∃ T, openCantor T ∧ ∀ r, mem r T ↔ mem r U ∧ mem r V := by
  have hd : (Set.univ : Set M).Definable₁ L {r | mem r V} :=
    parameters (M := M) (n := 1) (k := 1)
      (dmem (α := Fin 1 ⊕ Fin 1) (.inr 0) (.inl 0)) ![V]
  obtain ⟨T,hT⟩ := zf_separation h U hd
  refine ⟨T,⟨fun r hr => hu.1 r ((hT r).mp hr).1,?_⟩,hT⟩
  intro r hr
  obtain ⟨hru,hrv⟩ := (hT r).mp hr
  obtain ⟨i,hi,hUi⟩ := hu.2 r hru
  obtain ⟨j,hj,hVj⟩ := hv.2 r hrv
  obtain ⟨n,hn,hin,hjn⟩ := DenseChoice.above h hi hj
  exact ⟨n,hn,fun x hx he => (hT x).mpr
    ⟨hUi x hx (agrees_shorten he (fun k hk => hn.transitive h i k hin hk)),
     hVj x hx (agrees_shorten he (fun k hk => hn.transitive h j k hjn hk))⟩⟩

theorem lowCover.refine (h : M ⊨ zf) {μ X b U V : M} (hm : borelProbability μ)
    (hb : unitCut b) (hl : lowCover μ X b U) (hv : openCantor V) (hx : sub X V) :
    ∃ W q Y y, nat q ∧ banCode q W ∧ sub W U ∧ sub W V ∧
      (∀ r, mem r Y ↔ mem r U ∧ ¬mem r W) ∧ app μ Y y ∧ sub y b := by
  obtain ⟨hu,o,i,t,f,e,a,v,ho,hi,ht,hf,hfe,hbe,ha,hvu,j,haj,hsmall,hlow⟩ := hl
  obtain ⟨T,hT,hinter⟩ := open_inter h hu.1 hv
  obtain ⟨F,D,hF,hborel,hinc,hun,hban⟩ := hT.exhaust h
  have hex : ∃ k W, nat k ∧ app F k W ∧ (zero a ∨ ∃ w, app μ W w ∧ app w a e) := by
    rcases hlow with hz|hlevel
    · obtain ⟨W,hw⟩ := read hF ha
      exact ⟨a,W,ha,hw,.inl hz⟩
    obtain ⟨u,hu',_,_⟩ := hm.value (hT.borel h)
    have hcover : coversOpen X T :=
      ⟨hT,hT.borel h,fun r hr => (hinter r).mpr ⟨hu.2.2 r hr,hx r hr⟩⟩
    obtain ⟨p,hp,hmemp⟩ := hlevel T u hcover hu'
    obtain ⟨k,W,w,hk,hW,hw,hpw⟩ :=
      hm.continuous_below h hF hborel hinc hun hu' hmemp
    exact ⟨k,W,hk,hW,.inr ⟨w,hw,p,hp,hpw⟩⟩
  obtain ⟨k,W,hk,hW,hlevel⟩ := hex
  obtain ⟨hsub,q,hq,hcode⟩ := hban k W hk hW
  have hs : sub W U := fun r hr => ((hinter r).mp (hsub r hr)).1
  obtain ⟨Y,hY,hY'⟩ := borel_diff h hu.2.1 (hborel k W hk hW)
  obtain ⟨y,hy,_,_⟩ := hm.value hY
  exact ⟨W,q,Y,y,hq,hcode,hs,fun r hr => ((hinter r).mp (hsub r hr)).2,hY',hy,
    scale_bound h hm hb ho hi ht hf hfe hbe ha hvu haj hsmall
      (hborel k W hk hW) hs hy hY' hlevel⟩

end IU822Internal
