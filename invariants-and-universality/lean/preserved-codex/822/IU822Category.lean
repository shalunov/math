import IU822Opening
import IU822Step
import IU822Continuity

namespace IU822Internal
open FirstOrder FirstOrder.Language Oracle StrategyCoding DiagProb Code CodeChoice JoinProof OpenRead
universe u
variable {M : Type u} [L.Structure M]

theorem safeEverywhere (h : M ⊨ zf) {z b r : M}
    (ht : ∀ i, nat i → through z b r i) : ∀ i, nat i → safeAt z r i := by
  intro i hi
  obtain ⟨j,hj⟩ := zf_succ h i
  exact (ht j (hi.succ h hj)).1 i hj.self

theorem categoryWins.not_first (h : M ⊨ zf) (had : internalAD M) {A s b : M}
    (hwin : categoryWins A s b) (hs : strategy s) (hb : zero b) : False := by
  obtain ⟨r,hr,hop⟩ := hwin.opening h hs hb
  obtain ⟨w,hcode⟩ := ad_winningCode h had A hr.1
  have hw := hcode.binary_code
  obtain ⟨t,ht,hpick⟩ := zf_pick (s := s) (r := r) h hw
  obtain ⟨z,hz,h1,h2⟩ := zf_play h hs ht
  have hf : onSide z s b := ⟨fun _ => h1,fun hn => (hn hb).elim⟩
  have hg : againstSide z t b := ⟨fun hn => (hn hb).elim,fun _ => h2⟩
  have hp : playsPick s r w t := ⟨ht,hpick⟩
  have hth := zf_through h hwin hs hw hr hz hf hp hg hop
  have hsafe := safeEverywhere h hth
  rcases hwin.1 hb z hz h1 with ⟨_,_,i,he,hi,_,hbad⟩|⟨_,hbad⟩
  · exact hbad (hsafe i (he.nat.2.2.succ h hi)).1
  refine hbad ⟨r,w,⟨hr.1,hw,?_,?_⟩,hcode⟩
  · intro i hi
    obtain ⟨⟨p,n,v,hp',_⟩,hpr⟩ := hsafe i hi
    exact ⟨p,n,v,hp',hpr p n v hp'⟩
  intro k hk
  obtain ⟨e,he⟩ := zf_add h hk hk
  obtain ⟨i,hei⟩ := zf_succ h e
  obtain ⟨j,hij⟩ := zf_succ h i
  have hi := he.nat.2.2.succ h hei
  have hpos : position i k := ⟨e,he,.inr hei⟩
  have ho : ¬ owns b i := by
    rintro ⟨_,_,hf',⟨_,rfl⟩|⟨hn,_⟩⟩
    · exact disjointTurns h he hf' hei
    · exact hn hb
  obtain ⟨p,a,v,n,hp',ha,hv,hrep,_⟩ :=
    (hth i hi).action h hwin hs hw hr hf hp hg hi hpos ho
  obtain ⟨_,⟨u,l,hu⟩,_⟩ := hrep.realized h hs hz hf hp' ha hi hij
  exact ⟨e,i,u,l,v,he,hei,hu,hv⟩

theorem stable_replies (h : M ⊨ zf) {A s b r w t z : M} (hb : ¬zero b)
    (hwin : categoryWins A s b) (hs : strategy s) (hw : binary w) (hr : regularInput s r)
    (hz : baire z) (hf : onSide z s b) (ht : playsPick s r w t) (hg : againstSide z t b)
    (hth : ∀ i, nat i → through z b r i) :
    ∀ i, nat i → stableAt s r w z i := by
  have hd : (Set.univ : Set M).Definable₁ L {i | stableAt s r w z i} :=
    parameters (M := M) (n := 4) (k := 1)
      (dstableAt (α := Fin 4 ⊕ Fin 1) (.inl 0) (.inl 1) (.inl 2) (.inl 3) (.inr 0)) ![s,r,w,z]
  refine zf_induction h hd ?_ ?_
  · exact fun o ho => ⟨o,ho.nat h,fun _ _ _ _ i hi => (ho i hi).elim⟩
  intro i j hi ih hij
  obtain ⟨m,hm,hagree⟩ := show stableAt s r w z i from ih
  have next : ∃ l, nat l ∧ ∀ x y, agrees x r l → selectedPlay s x w y →
      agrees z y i → ∀ v, app z i v ↔ app y i v := by
    by_cases ho : owns b i
    · obtain ⟨p,a,hp,ha,hza⟩ := Continue.on_turn h hf.1 hf.2 ho
      refine ⟨m,hm,?_⟩
      rintro x y _ ⟨hy,hy2,_⟩ he
      obtain ⟨p',a',hp',ha',hya'⟩ :=
        Continue.on_turn h (fun h0 => (hb h0).elim) (fun _ => hy2) ho
      have eq := prefix_eq h he hp hp'
      subst p'
      have ea := (hs.eval hp.1).unique ha' ha
      subst a'
      exact hz.sameAt hy hza hya'
    obtain ⟨k,hk,_⟩ := position_unique h hi
    obtain ⟨p,a,_,n,hp,hza,_,hn,hc⟩ :=
      (hth i hi).action h hwin hs hw hr hf ht hg hi hk ho
    refine ⟨n,hn.length,?_⟩
    rintro x y hxr ⟨hy,_,t',ht',htp,hy1⟩ he
    obtain ⟨p',a',hp',ha',hya'⟩ :=
      Continue.off_turn h (fun _ => hy1) (fun h0 => (hb h0).elim) hi ho
    have eq := prefix_eq h he hp hp'
    subst p'
    have ea := (ht'.eval hp.1).unique ha' ((htp p i a hp.1).mpr (hc x hxr))
    subst a'
    exact hz.sameAt hy hza hya'
  obtain ⟨n,hn,hnext⟩ := next
  obtain ⟨l,hl,hml,hnl⟩ := DenseChoice.above h hm hn
  refine ⟨l,hl,?_⟩
  intro x y hxr hy
  have he := hagree x y (agrees_shorten hxr (fun k hk => hl.transitive h m k hml hk)) hy
  intro k hk
  rcases (hij k).mp hk with hki | rfl
  · exact he k hki
  · exact hnext x y (agrees_shorten hxr (fun k hk => hl.transitive h n k hnl hk)) hy he

theorem ad_category_lookup (h : M ⊨ zf) (had : internalAD M) (A : M) :
    ∃ c E, binary c ∧ comeager E ∧ ∀ r, mem r E → lookupDomain A c r := by
  obtain ⟨_,s,_,hs,hchoice⟩ := ad_categoryGame h had A
  obtain ⟨W,hW⟩ := zf_omega h
  obtain ⟨o,ho,_⟩ := hW.1.1
  rcases hchoice with h1|h2
  · have hwin : categoryWins A s o := ⟨fun _ => h1,fun hn => (hn ho).elim⟩
    exact (hwin.not_first h had hs ho).elim
  obtain ⟨b,hob⟩ := zf_succ h o
  have hb : ¬zero b := fun hb => hb o hob.self
  have hwin : categoryWins A s b := ⟨fun h0 => (hb h0).elim,fun _ => h2⟩
  obtain ⟨w,hw,_⟩ := zf_zeroBinary h ho
  obtain ⟨D,hD,hd⟩ := zf_regular_domain h s
  suffices ∃ c, binary c ∧ ∀ r, mem r D → lookupDomain A c r by
    obtain ⟨c,hc,hlook⟩ := this
    exact ⟨c,D,hc,hd,hlook⟩
  refine zf_selection h hs hw hd.1 ?_
  rintro r z hrd ⟨hz,hzs,t,ht,hpick,hzt⟩
  have hr := (hD r).mp hrd
  have hf : onSide z s b := ⟨fun h0 => (hb h0).elim,fun _ => hzs⟩
  have hg : againstSide z t b := ⟨fun _ => hzt,fun h0 => (hb h0).elim⟩
  have hp : playsPick s r w t := ⟨ht,hpick⟩
  have hth := zf_through h hwin hs hw hr hz hf hp hg (fun _ _ _ _ h0 => (hb h0).elim)
  refine ⟨?_,stable_replies h hb hwin hs hw hr hz hf hp hg hth⟩
  have hsafe := safeEverywhere h hth
  have hl : legal z := fun i hi => (hsafe i hi).1
  obtain ⟨_,v,_,hv,_,hv'⟩ := hl.outcome h hz
  have hout : writes z r v := by
    refine ⟨hr.1,hv,?_,hv'⟩
    intro i hi
    obtain ⟨⟨p,n,d,hp',_⟩,hpr⟩ := hsafe i hi
    exact ⟨p,n,d,hp',hpr p n d hp'⟩
  exact ⟨v,hout,categoryII_result h hz hl (h2 z hz hzs) hout⟩

theorem internal_category_diagonal (h : M ⊨ zf) (had : internalAD M)
    {A H : M} (ht : coneTest A H) :
    ∃ c E, binary c ∧ comeager E ∧ ∀ r d, mem r E → degree d → aboveJoin d c r →
      (row A r d ↔ mem r H) := by
  obtain ⟨c,E,hc,hE,hlookup⟩ := ad_category_lookup h had A
  exact ⟨c,E,hc,hE,fun r d hr => (hlookup r hr).diagonal h ht d⟩

end IU822Internal
