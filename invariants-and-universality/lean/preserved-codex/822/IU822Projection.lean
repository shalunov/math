import IU822Solovay
import IU822Batches
import IU822Budget

/-! A uniform lower bound on the open covers of the first-coordinate
projection of a winning strategy. At each turn a single clopen ban takes
care of the current exhaustion stage and of four possible continuations.
The reply strategy is defined by least-code search inside the structure. -/
namespace IU822Internal
open FirstOrder FirstOrder.Language Code DiagProb Oracle StrategyCoding JoinProof
  ClopenBans MeasureLimits OpenRead
universe u
variable {M : Type u} [L.Structure M]

namespace Projection

def apart (B C : M) : Prop :=
  ∀ x, (mem x B) → (¬ (mem x C))

theorem dapart {α : Type} (B C : α) :
    Expressible (M := M) (fun valuation => apart (valuation B) (valuation C)) :=
  dall (dimp (dmem (.inr ()) (.inl B)) (dnot (dmem (.inr ()) (.inl C))))

def combined (C B D : M) : Prop :=
  ∀ x, (mem x D) ↔ ((mem x C) ∨ (mem x B))

theorem dcombined {α : Type} (C B D : α) :
    Expressible (M := M) (fun valuation => combined (valuation C) (valuation B) (valuation D)) :=
  dall (diff (dmem (.inr ()) (.inl D)) (dor (dmem (.inr ()) (.inl C)) (dmem (.inr ()) (.inl B))))

def fit (μ β U C u : M) : Prop :=
  ∃ k b, (enc u k) ∧ ((app β k b) ∧ (∀ B v, (app μ B v) → ((sub B U) → ((apart B C) → (sub v b)))))

theorem dfit {α : Type} (μ β U C u : α) :
    Expressible (M := M) (fun valuation => fit (valuation μ) (valuation β) (valuation U) (valuation C) (valuation u)) :=
  dex (dex (dand (denc (.inl (.inl u)) (.inl (.inr ()))) (dand (dapp (.inl (.inl β)) (.inl (.inr ())) (.inr ())) (dall (dall (dimp (dapp (.inl (.inl (.inl (.inl μ)))) (.inl (.inr ())) (.inr ())) (dimp (dsub (.inl (.inr ())) (.inl (.inl (.inl (.inl U))))) (dimp (dapart (.inl (.inr ())) (.inl (.inl (.inl (.inl C))))) (dsub (.inr ()) (.inl (.inl (.inr ()))))))))))))

def afterBit (u a v : M) : Prop :=
  ∃ l m, (history u l) ∧ ((succ l m) ∧ ((history v m) ∧ ((agrees u v l) ∧ (app v l a))))

theorem dafterBit {α : Type} (u a v : α) :
    Expressible (M := M) (fun valuation => afterBit (valuation u) (valuation a) (valuation v)) :=
  dex (dex (dand (dhistory (.inl (.inl u)) (.inl (.inr ()))) (dand (dsucc (.inl (.inr ())) (.inr ())) (dand (dhistory (.inl (.inl v)) (.inr ())) (dand (dagrees (.inl (.inl u)) (.inl (.inl v)) (.inl (.inr ()))) (dapp (.inl (.inl v)) (.inl (.inr ())) (.inl (.inl a))))))))

def afterPair (u v : M) : Prop :=
  ∃ a, (bitPair a) ∧ (afterBit u a v)

theorem dafterPair {α : Type} (u v : α) :
    Expressible (M := M) (fun valuation => afterPair (valuation u) (valuation v)) :=
  dex (dand (dbitPair (.inr ())) (dafterBit (.inl u) (.inr ()) (.inl v)))

def used (p j x : M) : Prop :=
  ∃ k e i q B, (mem k j) ∧ ((add k k e) ∧ ((succ e i) ∧ ((app p i q) ∧ ((banCode q B) ∧ (mem x B)))))

theorem dused {α : Type} (p j x : α) :
    Expressible (M := M) (fun valuation => used (valuation p) (valuation j) (valuation x)) :=
  dex (dex (dex (dex (dex (dand (dmem (.inl (.inl (.inl (.inl (.inr ()))))) (.inl (.inl (.inl (.inl (.inl j)))))) (dand (dadd (.inl (.inl (.inl (.inl (.inr ()))))) (.inl (.inl (.inl (.inl (.inr ()))))) (.inl (.inl (.inl (.inr ()))))) (dand (dsucc (.inl (.inl (.inl (.inr ())))) (.inl (.inl (.inr ())))) (dand (dapp (.inl (.inl (.inl (.inl (.inl p))))) (.inl (.inl (.inr ()))) (.inl (.inr ()))) (dand (dbanCode (.inl (.inr ())) (.inr ())) (dmem (.inl (.inl (.inl (.inl (.inl x))))) (.inr ())))))))))))

def covered (p j C : M) : Prop :=
  ∀ x, (mem x C) ↔ (used p j x)

theorem dcovered {α : Type} (p j C : α) :
    Expressible (M := M) (fun valuation => covered (valuation p) (valuation j) (valuation C)) :=
  dall (diff (dmem (.inr ()) (.inl C)) (dused (.inl p) (.inl j) (.inr ())))

def ready (μ β U p j u C : M) : Prop :=
  ∃ e i d, (add j j e) ∧ ((succ e i) ∧ ((evenPart p i u) ∧ ((covered p j C) ∧ ((banCode d C) ∧ (fit μ β U C u)))))

theorem dready {α : Type} (μ β U p j u C : α) :
    Expressible (M := M) (fun valuation => ready (valuation μ) (valuation β) (valuation U) (valuation p) (valuation j) (valuation u) (valuation C)) :=
  dex (dex (dex (dand (dadd (.inl (.inl (.inl j))) (.inl (.inl (.inl j))) (.inl (.inl (.inr ())))) (dand (dsucc (.inl (.inl (.inr ()))) (.inl (.inr ()))) (dand (devenPart (.inl (.inl (.inl p))) (.inl (.inr ())) (.inl (.inl (.inl u)))) (dand (dcovered (.inl (.inl (.inl p))) (.inl (.inl (.inl j))) (.inl (.inl (.inl C)))) (dand (dbanCode (.inr ()) (.inl (.inl (.inl C)))) (dfit (.inl (.inl (.inl μ))) (.inl (.inl (.inl β))) (.inl (.inl (.inl U))) (.inl (.inl (.inl C))) (.inl (.inl (.inl u)))))))))))

def good (μ β U j u C q : M) : Prop :=
  ∃ B D, (charged μ β u q B) ∧ ((combined C B D) ∧ ((∀ X, (stage U j X) → (sub X D)) ∧ (∀ v, (afterPair u v) → (fit μ β U D v))))

theorem dgood {α : Type} (μ β U j u C q : α) :
    Expressible (M := M) (fun valuation => good (valuation μ) (valuation β) (valuation U) (valuation j) (valuation u) (valuation C) (valuation q)) :=
  dex (dex (dand (dcharged (.inl (.inl μ)) (.inl (.inl β)) (.inl (.inl u)) (.inl (.inl q)) (.inl (.inr ()))) (dand (dcombined (.inl (.inl C)) (.inl (.inr ())) (.inr ())) (dand (dall (dimp (dstage (.inl (.inl (.inl U))) (.inl (.inl (.inl j))) (.inr ())) (dsub (.inr ()) (.inl (.inr ()))))) (dall (dimp (dafterPair (.inl (.inl (.inl u))) (.inr ())) (dfit (.inl (.inl (.inl μ))) (.inl (.inl (.inl β))) (.inl (.inl (.inl U))) (.inl (.inr ())) (.inr ()))))))))

def plan (μ β U p q : M) : Prop :=
  (nat q) ∧ (∀ j u C, (ready μ β U p j u C) → (good μ β U j u C q))

theorem dplan {α : Type} (μ β U p q : α) :
    Expressible (M := M) (fun valuation => plan (valuation μ) (valuation β) (valuation U) (valuation p) (valuation q)) :=
  dand (dnat q) (dall (dall (dall (dimp (dready (.inl (.inl (.inl μ))) (.inl (.inl (.inl β))) (.inl (.inl (.inl U))) (.inl (.inl (.inl p))) (.inl (.inl (.inr ()))) (.inl (.inr ())) (.inr ())) (dgood (.inl (.inl (.inl μ))) (.inl (.inl (.inl β))) (.inl (.inl (.inl U))) (.inl (.inl (.inr ()))) (.inl (.inr ())) (.inr ()) (.inl (.inl (.inl q))))))))

def first (μ β U p q : M) : Prop :=
  (plan μ β U p q) ∧ (∀ t, (mem t q) → (¬ (plan μ β U p t)))

theorem dfirst {α : Type} (μ β U p q : α) :
    Expressible (M := M) (fun valuation => first (valuation μ) (valuation β) (valuation U) (valuation p) (valuation q)) :=
  dand (dplan μ β U p q) (dall (dimp (dmem (.inr ()) (.inl q)) (dnot (dplan (.inl μ) (.inl β) (.inl U) (.inl p) (.inr ())))))

def firstEntry (μ β U p t : M) : Prop :=
  ∃ q, (orderedPair t p q) ∧ (first μ β U p q)

theorem dfirstEntry {α : Type} (μ β U p t : α) :
    Expressible (M := M) (fun valuation => firstEntry (valuation μ) (valuation β) (valuation U) (valuation p) (valuation t)) :=
  dex (dand (dorderedPair (.inl t) (.inl p) (.inr ())) (dfirst (.inl μ) (.inl β) (.inl U) (.inl p) (.inr ())))

def state (μ β U z r j : M) : Prop :=
  ∃ e i p C u, (add j j e) ∧ ((succ e i) ∧ ((prefixOf z p i) ∧ ((ready μ β U p j u C) ∧ (¬ (mem r C)))))

theorem dstate {α : Type} (μ β U z r j : α) :
    Expressible (M := M) (fun valuation => state (valuation μ) (valuation β) (valuation U) (valuation z) (valuation r) (valuation j)) :=
  dex (dex (dex (dex (dex (dand (dadd (.inl (.inl (.inl (.inl (.inl j))))) (.inl (.inl (.inl (.inl (.inl j))))) (.inl (.inl (.inl (.inl (.inr ())))))) (dand (dsucc (.inl (.inl (.inl (.inl (.inr ()))))) (.inl (.inl (.inl (.inr ()))))) (dand (dprefixOf (.inl (.inl (.inl (.inl (.inl z))))) (.inl (.inl (.inr ()))) (.inl (.inl (.inl (.inr ()))))) (dand (dready (.inl (.inl (.inl (.inl (.inl μ))))) (.inl (.inl (.inl (.inl (.inl β))))) (.inl (.inl (.inl (.inl (.inl U))))) (.inl (.inl (.inr ()))) (.inl (.inl (.inl (.inl (.inl j))))) (.inr ()) (.inl (.inr ()))) (dnot (dmem (.inl (.inl (.inl (.inl (.inl r))))) (.inl (.inr ()))))))))))))

theorem fit.mono {μ β U C D u : M} (hf : fit μ β U C u) (hs : sub C D) :
    fit μ β U D u := by
  obtain ⟨k,b,hk,hb,hcost⟩ := hf
  exact ⟨k,b,hk,hb,fun B v hv hsub hd =>
    hcost B v hv hsub (fun x hx hc => hd x hx (hs x hc))⟩

theorem afterBit.unique (h : M ⊨ zf) {u a v w : M} (hv : afterBit u a v)
    (hw : afterBit u a w) : v = w := by
  obtain ⟨l,m,hl,hm,⟨_,_,_,gv⟩,hav,hva⟩ := hv
  obtain ⟨i,j,hi,hj,⟨_,_,_,gw⟩,haw,hwa⟩ := hw
  have ei := history_length h hi hl
  subst i
  have ej := zf_succ_unique h hj hm
  subst j
  refine graph.ext h gv gw ?_
  intro n b
  have same (hn : mem n m) : app v n b ↔ app w n b := by
    rcases (hm n).mp hn with hnl | rfl
    · exact (hav n hnl b).symm.trans (haw n hnl b)
    exact ⟨fun hb => app_unique gv hva hb ▸ hwa, fun hb => app_unique gw hwa hb ▸ hva⟩
  exact ⟨fun ha => (same (app_typed gv ha).1).mp ha,
    fun ha => (same (app_typed gw ha).1).mpr ha⟩

theorem oneBranch (h : M ⊨ zf) {μ β U Y v : M} (hm : borelProbability μ)
    (hβ : sequenceIn β Y) (hpos : ∀ k b, nat k → app β k b → unitCut b ∧ ¬zero b)
    (hu : openCantor U) (hv : app μ U v) (u a : M) :
    ∃ q B, banCode q B ∧ sub B U ∧ ∀ t, afterBit u a t → fit μ β U B t := by
  by_cases he : ∃ t, afterBit u a t
  · obtain ⟨t,ht⟩ := he
    obtain ⟨_,_,_,_,htt,_⟩ := id ht
    obtain ⟨k,hk,_⟩ := enc_total h htt
    obtain ⟨b,hb⟩ := read hβ hk.nat
    obtain ⟨hc,hp⟩ := hpos k b hk.nat hb
    obtain ⟨q,B,R,y,_,hban,hsub,hdiff,hy,hyb⟩ := hm.batch h hu hv hc hp
    refine ⟨q,B,hban,hsub,?_⟩
    intro w hw
    have ew := hw.unique h ht
    subst w
    refine ⟨k,b,hk,hb,?_⟩
    intro X x hx hX ha
    have hXR : sub X R := fun r hr => (hdiff r).mpr ⟨hX r hr, ha r hr⟩
    exact fun p hpx => hyb p (Budget.mono h hm hx hy hXR p hpx)
  obtain ⟨o,ho⟩ := zf_empty h
  exact ⟨o,o,zf_ban_empty h ho,fun x hx => (ho x hx).elim,fun t ht => (he ⟨t,ht⟩).elim⟩

theorem bit_cases (h : M ⊨ zf) {o i c : M} (ho : zero o) (hi : succ o i)
    (hc : bit c) : c = o ∨ c = i := by
  rcases hc with hz | ⟨e,he,hec⟩
  · exact .inl (zf_zero_unique h hz ho)
  have ee := zf_zero_unique h he ho
  subst e
  exact .inr (zf_succ_unique h hec hi)

theorem twoBranches (h : M ⊨ zf) {μ β U Y v : M} (hm : borelProbability μ)
    (hβ : sequenceIn β Y) (hpos : ∀ k b, nat k → app β k b → unitCut b ∧ ¬zero b)
    (hu : openCantor U) (hv : app μ U v) (u b : M) (hb : nat b) :
    ∃ q B, banCode q B ∧ sub B U ∧
      ∀ t c a, bit c → pairCode b c a → afterBit u a t → fit μ β U B t := by
  obtain ⟨o,ho⟩ := zf_empty h
  obtain ⟨i,hi⟩ := zf_succ h o
  have hno := zero.nat h ho
  obtain ⟨a0,ha0⟩ := pairCode_total h hb hno
  obtain ⟨a1,ha1⟩ := pairCode_total h hb (hno.succ h hi)
  obtain ⟨_,_,h0,hs0,hf0⟩ := oneBranch h hm hβ hpos hu hv u a0
  obtain ⟨_,_,h1,hs1,hf1⟩ := oneBranch h hm hβ hpos hu hv u a1
  obtain ⟨q,B,_,_,hB,hmem⟩ := h0.union h h1
  refine ⟨q,B,hB,fun x hx => ((hmem x).mp hx).elim (hs0 x) (hs1 x),?_⟩
  intro t c a hc ha ht
  rcases bit_cases h ho hi hc with ec | ec
  · subst c
    have ea := ha.unique h ha0
    subst a
    exact (hf0 t ht).mono (fun x hx => (hmem x).mpr (.inl hx))
  · subst c
    have ea := ha.unique h ha1
    subst a
    exact (hf1 t ht).mono (fun x hx => (hmem x).mpr (.inr hx))

theorem fourBranches (h : M ⊨ zf) {μ β U Y v : M} (hm : borelProbability μ)
    (hβ : sequenceIn β Y) (hpos : ∀ k b, nat k → app β k b → unitCut b ∧ ¬zero b)
    (hu : openCantor U) (hv : app μ U v) (u : M) :
    ∃ q B, banCode q B ∧ sub B U ∧ ∀ t, afterPair u t → fit μ β U B t := by
  obtain ⟨o,ho⟩ := zf_empty h
  obtain ⟨i,hi⟩ := zf_succ h o
  have hno := zero.nat h ho
  obtain ⟨_,_,h0,hs0,hf0⟩ := twoBranches h hm hβ hpos hu hv u o hno
  obtain ⟨_,_,h1,hs1,hf1⟩ := twoBranches h hm hβ hpos hu hv u i (hno.succ h hi)
  obtain ⟨q,B,_,_,hB,hmem⟩ := h0.union h h1
  refine ⟨q,B,hB,fun x hx => ((hmem x).mp hx).elim (hs0 x) (hs1 x),?_⟩
  rintro t ⟨a,⟨b,c,hb,hc,ha⟩,ht⟩
  rcases bit_cases h ho hi hb with eb | eb
  · subst b
    exact (hf0 t c a hc ha ht).mono (fun x hx => (hmem x).mpr (.inl hx))
  · subst b
    exact (hf1 t c a hc ha ht).mono (fun x hx => (hmem x).mpr (.inr hx))

theorem good_exists (h : M ⊨ zf) {μ β U Y v p j u C : M} (hm : borelProbability μ)
    (hβ : sequenceIn β Y) (hpos : ∀ k b, nat k → app β k b → unitCut b ∧ ¬zero b)
    (hu : openCantor U) (hv : app μ U v) (hr : ready μ β U p j u C) :
    ∃ q, nat q ∧ good μ β U j u C q := by
  obtain ⟨_,_,_,he,_,_,_,hC,k,b,hk,hb,hcost⟩ := hr
  obtain ⟨_,T,hT,hts,hfit⟩ := fourBranches h hm hβ hpos hu hv u
  obtain ⟨X,_,hx,_,_,hX⟩ := stage_exists h U j he.nat.1
  obtain ⟨_,R,_,_,hR,hRX⟩ := hT.union h hX
  obtain ⟨q,B,hq,hbo,hB,hBR⟩ := hR.diff h hC
  obtain ⟨_,D,_,_,_,hD⟩ := hC.union h hB
  have hRD : sub R D := by
    intro x hxr
    by_cases hxc : mem x C
    · exact (hD x).mpr (.inl hxc)
    exact (hD x).mpr (.inr ((hBR x).mpr ⟨hxr,hxc⟩))
  have hsu : sub B U := fun x hxb =>
    ((hRX x).mp ((hBR x).mp hxb).1).elim (hts x) (hx.subset x)
  obtain ⟨a,ha,_⟩ := hm.value hbo
  refine ⟨q,hq,B,D,⟨k,a,b,hk,hB,ha,hb,hcost B a ha hsu
    (fun x hxb => ((hBR x).mp hxb).2)⟩,hD,?_,?_⟩
  · intro Z hz
    have ez := hz.unique h hx
    subst Z
    exact fun x hxx => hRD x ((hRX x).mpr (.inr hxx))
  exact fun t ht => (hfit t ht).mono (fun x hxt => hRD x ((hRX x).mpr (.inl hxt)))

theorem ready.unique (h : M ⊨ zf) {μ β U p j u C l t D : M}
    (ha : ready μ β U p j u C) (hb : ready μ β U p l t D) : j = l ∧ u = t ∧ C = D := by
  obtain ⟨e,i,_,he,hi,hu,hC,_⟩ := ha
  obtain ⟨f,m,_,hf,hm,ht,hD,_⟩ := hb
  have em := history_length h ht.1 hu.1
  subst m
  have ef := succ_injective h hm hi
  subst f
  have el := (position_unique h he.nat.2.2).unique
    (show position e l from ⟨e,hf,Or.inl rfl⟩) ⟨e,he,Or.inl rfl⟩
  subst l
  exact ⟨rfl,hu.unique h ht,zf_extensionality h C D (fun x => (hC x).trans (hD x).symm)⟩

theorem plan_exists (h : M ⊨ zf) {μ β U Y v : M} (hm : borelProbability μ)
    (hβ : sequenceIn β Y) (hpos : ∀ k b, nat k → app β k b → unitCut b ∧ ¬zero b)
    (hu : openCantor U) (hv : app μ U v) (p : M) :
    ∃ q, plan μ β U p q := by
  by_cases he : ∃ j u C, ready μ β U p j u C
  · obtain ⟨j,u,C,hr⟩ := he
    obtain ⟨q,hq,hg⟩ := good_exists h hm hβ hpos hu hv hr
    refine ⟨q,hq,?_⟩
    intro l t D hd
    obtain ⟨rfl,rfl,rfl⟩ := hr.unique h hd
    exact hg
  obtain ⟨o,ho⟩ := zf_empty h
  exact ⟨o,zero.nat h ho,fun j u C hr => (he ⟨j,u,C,hr⟩).elim⟩

theorem first_exists (h : M ⊨ zf) {μ β U p : M} (he : ∃ q, plan μ β U p q) :
    ∃! q, first μ β U p q := by
  obtain ⟨w,hw⟩ := zf_omega h
  have hd : (Set.univ : Set M).Definable₁ L {q | plan μ β U p q} :=
    parameters (M := M) (n := 4) (k := 1)
      (dplan (α := Fin 4 ⊕ Fin 1) (.inl 0) (.inl 1) (.inl 2) (.inl 3) (.inr 0))
      ![μ,β,U,p]
  obtain ⟨D,hD⟩ := zf_separation h w hd
  have memD {q : M} (hq : plan μ β U p q) : mem q D :=
    (hD q).mpr ⟨(hw.mem_iff _).mpr hq.1,hq⟩
  obtain ⟨t,ht⟩ := he
  obtain ⟨q,hq,hmin⟩ := zf_foundation h D ⟨t,memD ht⟩
  have hp : plan μ β U p q := ((hD q).mp hq).2
  refine ⟨q,⟨hp,fun _ hmq hpm => hmin _ hmq (memD hpm)⟩,?_⟩
  intro u hu
  rcases compare_nat h hp.1 hu.1.1 with e | e | e
  · exact (hmin _ e (memD hu.1)).elim
  · exact e
  exact (hu.2 q e hp).elim

theorem opponent (h : M ⊨ zf) {μ β U Y v : M} (hm : borelProbability μ)
    (hβ : sequenceIn β Y) (hpos : ∀ k b, nat k → app β k b → unitCut b ∧ ¬zero b)
    (hu : openCantor U) (hv : app μ U v) :
    ∃ t, strategy t ∧ ∀ p q, app t p q → plan μ β U p q := by
  obtain ⟨W,hW⟩ := zf_omega h
  obtain ⟨H,hH⟩ := zf_historyCarrier h
  have hd : (Set.univ : Set M).Definable₂ L {a | firstEntry μ β U a.1 a.2} :=
    parameters (M := M) (n := 3) (k := 2)
      (dfirstEntry (α := Fin 3 ⊕ Fin 2) (.inl 0) (.inl 1) (.inl 2) (.inr 0) (.inr 1))
      ![μ,β,U]
  obtain ⟨t,gt,et⟩ := CodeChoice.replaceGraph h H W (first μ β U) hd
    (fun p _ => first_exists h (plan_exists h hm hβ hpos hu hv p))
    (fun _ _ _ hf => (hW.mem_iff _).mpr hf.1.1)
  exact ⟨t,⟨W,H,hW,hH,gt⟩,fun p q ha => ((et p q (app_typed gt ha).1).mp ha).1⟩

theorem used_transfer (h : M ⊨ zf) {j e i p z x : M}
    (he : add j j e) (hi : succ e i) (ha : agrees p z i)
    (hp : used p j x) : used z j x := by
  obtain ⟨k,d,l,q,B,hk,hd,hl,hq,hB,hx⟩ := hp
  have hde := Bans.double_lt h he k d hk hd
  have hli := (hi l).mpr (Sim.succ_le h he.nat.2.2 d l hde hl)
  exact ⟨k,d,l,q,B,hk,hd,hl,(ha l hli q).mp hq,hB,hx⟩

theorem covered.transfer (h : M ⊨ zf) {j e i p z C : M}
    (hc : covered p j C) (he : add j j e) (hi : succ e i) (ha : agrees p z i) :
    covered z j C :=
  fun x => (hc x).trans
    ⟨used_transfer h he hi ha,used_transfer h he hi (agrees_symm ha)⟩

theorem covered.step (h : M ⊨ zf) {z j l e i C q B D : M} (hc : covered z j C)
    (hl : succ j l) (he : add j j e) (hi : succ e i) (hq : app z i q)
    (hz : baire z) (hb : banCode q B) (hd : combined C B D) : covered z l D := by
  intro x
  refine (hd x).trans ⟨?_,?_⟩
  · rintro (hx | hx)
    · obtain ⟨k,f,m,t,V,hk,hf,hm,ht,hV,hx'⟩ := (hc x).mp hx
      exact ⟨k,f,m,t,V,(hl k).mpr (.inl hk),hf,hm,ht,hV,hx'⟩
    exact ⟨j,e,i,q,B,hl.self,he,hi,hq,hb,hx⟩
  · rintro ⟨k,f,m,t,V,hk,hf,hm,ht,hV,hx⟩
    rcases (hl k).mp hk with hkj | rfl
    · exact .inl ((hc x).mpr ⟨k,f,m,t,V,hkj,hf,hm,ht,hV,hx⟩)
    have ef := zf_add_unique h hf he
    subst f
    have em := zf_succ_unique h hm hi
    subst m
    obtain ⟨_,_,gz⟩ := hz
    have et := app_unique gz ht hq
    subst t
    exact .inr (hV.unique h hb ▸ hx)

theorem nextPair (h : M ⊨ zf) {z j l e i f m p q u v : M}
    (hl : succ j l) (he : add j j e) (hi : succ e i) (hf : add l l f) (hm : succ f m)
    (hp : prefixOf z p i) (hq : prefixOf z q m)
    (hu : evenPart p i u) (hv : evenPart q m v) (hr : restricted q m) :
    afterPair u v := by
  obtain ⟨t,ht⟩ := zf_succ h l
  have hul := hu.length h he hi hl
  have hvt := hv.length h hf hm ht
  obtain ⟨_,_,_,gv⟩ := id hvt
  obtain ⟨a,ha,_⟩ := gv.2 l ht.self
  refine ⟨a,hr.bit h hv l a ha,l,t,hul,ht,hvt,?_,ha⟩
  intro n hn b
  have hn' := hf.nat.1.mem_nat h n hn
  obtain ⟨d,hd⟩ := zf_add h hn' hn'
  have hdi := (Bans.double_domain h he hi hl hd).mp hn
  have hdm := (hm d).mpr (.inl (Bans.double_lt h hf n d hn hd))
  exact (hu.read h hd b).trans ((hp.2 d hdi b).trans
    ((hq.2 d hdm b).symm.trans (hv.read h hd b).symm))

theorem state.step (h : M ⊨ zf) {μ β U z r w j l t : M} (hz : baire z)
    (ht : ∀ p q, app t p q → plan μ β U p q) (hf : followsII z t)
    (hw : writesPair z r w) (hb : clearBans μ β z r) (hj : nat j)
    (hs : state μ β U z r j) (hl : succ j l) :
    state μ β U z r l ∧ ∀ X, stage U j X → ¬mem r X := by
  obtain ⟨e,i,p,C,u,he,hi,hp,hr,hmiss⟩ := hs
  obtain ⟨f,m,d,_,_,hu,hC,hban,_⟩ := id hr
  have em := history_length h hu.1 hp.1
  subst m
  obtain ⟨g,k,p',q,hg,hk,hp',htq,hq⟩ := hf j hj
  have eg := zf_add_unique h hg he
  subst g
  have ek := zf_succ_unique h hk hi
  subst k
  have ep := CodeChoice.prefix_eq h (agrees_refl z i) hp' hp
  subst p'
  obtain ⟨B,D,hcharge,hD,hstage,hfit⟩ := (ht p q htq).2 j u C hr
  have hmissB := hb p i u q B hp hu hq hcharge
  have hmissD : ¬mem r D := fun hrd => ((hD r).mp hrd).elim hmiss hmissB
  refine ⟨?_,fun X hX hx => hmissD (hstage X hX r hx)⟩
  obtain ⟨_,_,_,_,hB,_⟩ := hcharge
  obtain ⟨_,c,_,hc⟩ := hban.union_of h hB hD
  have hzd := (hC.transfer h he hi hp.2).step h hl he hi hq hz hB hD
  have hnl := hj.succ h hl
  obtain ⟨g,hg⟩ := zf_add h hnl hnl
  obtain ⟨k,hk⟩ := zf_succ h g
  obtain ⟨a,ha,_⟩ := zf_playPrefix h hz (hg.nat.2.2.succ h hk)
  obtain ⟨v,hv,_⟩ := zf_evenPart h ha.1 hg hk
  have hnext := nextPair h hl he hi hg hk hp ha hu hv (hw.restricted h hz ha)
  exact ⟨g,k,a,D,v,hg,hk,ha,⟨g,k,c,hg,hk,hv,hzd.transfer h hg hk
    (agrees_symm ha.2),hc,hfit v hnext⟩,hmissD⟩

theorem misses (h : M ⊨ zf) {μ β U z r w t o : M} (hz : baire z)
    (ht : ∀ p q, app t p q → plan μ β U p q) (hf : followsII z t)
    (hw : writesPair z r w) (hb : clearBans μ β z r) (ho : zero o)
    (hs : state μ β U z r o) (hu : openCantor U) : ¬mem r U := by
  have hd : (Set.univ : Set M).Definable₁ L {j | state μ β U z r j} :=
    parameters (M := M) (n := 5) (k := 1)
      (dstate (α := Fin 5 ⊕ Fin 1) (.inl 0) (.inl 1) (.inl 2) (.inl 3) (.inl 4) (.inr 0))
      ![μ,β,U,z,r]
  have hall : ∀ j, nat j → state μ β U z r j := by
    refine zf_induction h hd ?_ ?_
    · intro a ha
      exact zf_zero_unique h ho ha ▸ hs
    · intro i j hi ih hij
      exact (state.step h hz ht hf hw hb hi ih hij).1
  intro hr
  obtain ⟨n,hn,hmem⟩ := hu.2 r hr
  obtain ⟨p,hp,_⟩ := zf_playPrefix h (hw.1.baire h) hn
  obtain ⟨k,hk,_⟩ := enc_total h hp.1
  obtain ⟨j,hj⟩ := zf_succ h k
  obtain ⟨l,hl⟩ := zf_succ h j
  have hnj := hk.nat.succ h hj
  obtain ⟨X,_,hX,_⟩ := stage_exists h U j hnj
  apply (state.step h hz ht hf hw hb hnj (hall j hnj) hl).2 X hX
  exact (hX r).mpr ⟨hw.1,k,hj.self,p,n,hk,hp,
    fun y hy hpy => hmem y hy (agrees_trans (agrees_symm hpy.2) hp.2)⟩

theorem commonStart (h : M ⊨ zf) {s o i : M} (hs : strategy s)
    (ho : zero o) (hi : succ o i) :
    ∃ p, history p i ∧ ∀ z, baire z → followsI z s → prefixOf z p i := by
  obtain ⟨n,_,hop⟩ := CodeChoice.opening h hs ho
  obtain ⟨y,hy,hI,_⟩ := zf_play h hs hs
  obtain ⟨p,hp,_⟩ := zf_playPrefix h hy ((ho.nat h).succ h hi)
  refine ⟨p,hp.1,fun z hz hf => ⟨hp.1,?_⟩⟩
  intro j hj a
  have ej := ((hi j).mp hj).elim (fun hjo => (ho j hjo).elim) id
  subst j
  exact (hp.2 o hi.self a).trans (CodeChoice.eq_move hy hz (hop y hI) (hop z hf) a)

end Projection

/-- The charge at the common initial word bounds the projection from below.
Every counterexample open cover would give a legal defeating strategy. -/
theorem zf_projection (h : M ⊨ zf) {μ β Y A P s : M} (hm : borelProbability μ)
    (hβ : sequenceIn β Y) (hpos : ∀ k b, nat k → app β k b → unitCut b ∧ ¬zero b)
    (hs : strategy s) (hwin : ∀ z, baire z → followsI z s → solovay A μ β P z) :
    ∃ b, unitCut b ∧ ¬zero b ∧ ∀ U v, openCantor U → app μ U v →
      (∀ z r w, baire z → followsI z s → writesPair z r w → mem r U) → ¬sub v b := by
  obtain ⟨o,ho⟩ := zf_empty h
  obtain ⟨i,hi⟩ := zf_succ h o
  have he := zf_add_zero h (zero.nat h ho) ho
  obtain ⟨p,hp,hstart⟩ := Projection.commonStart h hs ho hi
  obtain ⟨u,hu,_⟩ := zf_evenPart h hp he hi
  obtain ⟨k,hk,_⟩ := enc_total h (hu.length h he hi hi)
  obtain ⟨b,hb⟩ := read hβ hk.nat
  obtain ⟨hc,hn⟩ := hpos k b hk.nat hb
  refine ⟨b,hc,hn,?_⟩
  intro U v hU hv hcover hsub
  obtain ⟨t,ht,htp⟩ := Projection.opponent h hm hβ hpos hU hv
  obtain ⟨z,hz,hI,hII⟩ := zf_play h hs ht
  obtain ⟨r,w,hw,_,_,hclear⟩ := hwin z hz hI
  have hcov : Projection.covered p o o := by
    intro x
    refine ⟨fun hx => (ho x hx).elim,?_⟩
    rintro ⟨j,_,_,_,_,hj,_⟩
    exact (ho j hj).elim
  have hfit : Projection.fit μ β U o u :=
    ⟨k,b,hk,hb,fun _ _ ha hsu _ x hx => hsub x (Budget.mono h hm ha hv hsu x hx)⟩
  have hinit : Projection.state μ β U z r o :=
    ⟨o,i,p,o,u,he,hi,hstart z hz hI,⟨o,i,o,he,hi,hu,hcov,zf_ban_empty h ho,hfit⟩,ho r⟩
  exact Projection.misses h hz htp hII hw hclear ho hinit hU (hcover z r w hz hI hw)

end IU822Internal
