import IU846BlockGame

/-! The two-move extension argument of the public IU822Density and
IU822Step, specialized to the ordinary block game. The legal-turn premise
is derived from this game's internal payoff. -/
open FirstOrder FirstOrder.Language IU822Internal
open IU822Internal.Code IU822Internal.Oracle IU822Internal.StrategyCoding
open IU822Internal.DiagProb IU822Internal.JoinProof IU822Internal.OpenRead
namespace IU846.Game
universe u
variable {M : Type u} [L.Structure M]

theorem forces.admits (h : M ⊨ zf) {A s b p i v r : M}
    (hw : forces A s b) (hs : strategy s) (hp : history p i)
    (ho : obeys s b p i) (hl : priorLegal p i) (own : ¬owns b i) (hv : bit v)
    (hr : regularInput s r)
    (hprev : ∀ j q n d, mem j i → blockAt p j q n d → prefixOf r q n) :
    admitsReply s p v r := by
  obtain ⟨w, hW⟩ := zf_omega h
  have hnv := (hW.mem_iff v).mp (bit_mem_omega h hW hv)
  have hi : nat i := by
    obtain ⟨W, hw', hiw, _⟩ := hp
    exact ⟨W, hw', hiw⟩
  refine hr.success h hp hnv (fun n hn => ?_)
  obtain ⟨u, l, hu, hil, hnl, hru, hext⟩ := ReplyDensity.long_prefix h hi hn hl hr.1 hprev
  obtain ⟨j, q, a, hij, hq, hpq, hqa, hblock, hlq, hoq, hown⟩ :=
    ReplyDensity.push h hp ho hl own hv hu hil hext
  obtain ⟨z, hz, hqz, fi, fii⟩ := zf_continue h hs hq hoq
  have hj := hi.succ h hij
  have hprior : priorLegal z j := hlq.transfer h hj hqz.2
  have hleg := hw.legalTurn h hz fi fii hown hprior
  obtain ⟨q', d, hq', hd, hzd⟩ := Continue.on_turn h fi fii hown
  have eq := CodeChoice.prefix_eq h (agrees_refl z j) hq' hqz
  subst q'
  have hpz : prefixOf z p i := ⟨hp, fun k hk x => (hpq.2 k hk x).trans
    (hqz.2 k ((hij k).mpr (.inl hk)) x)⟩
  have hza := (hqz.2 i hij.self a).mp hqa
  have hzu := hblock.transfer (z := z) (fun x => (hqz.2 i hij.self x).mp)
  have hkeep := hleg
  obtain ⟨t, m, c, ht, hprev'⟩ := hkeep
  obtain ⟨u', l', v', hu', hlong⟩ := hprev' i hi hij
  obtain ⟨eu, el, ev⟩ := blockAt.unique h hz hu' hzu
  subst u' l' v'
  obtain ⟨x, hx, hxt⟩ := ht.1.extend h
  refine ⟨x, hx, ?_, a, m, z, i, j, q, d, u, l, t, c, hz, hpz, hij, hza,
    hprior i hij.self, hzu, hqz, hd, hzd, hleg, ht, hxt⟩
  intro k hk y
  have hkl := hu.length.transitive h n k hnl hk
  have hkm := ht.1.length.transitive h l k hlong.1 hkl
  exact (hxt.2 k hkm y).symm.trans ((hlong.2 k hkl y).symm.trans (hru.2 k hkl y))

theorem forces.action (h : M ⊨ zf) {A s b r w z t i k : M}
    (hwin : forces A s b) (hs : strategy s) (hw : binary w) (hr : regularInput s r)
    (hf : onSide z s b) (ht : playsPick s r w t) (hg : againstSide z t b)
    (hi : nat i) (hk : position i k) (hth : through z b r i) (ho : ¬owns b i) :
    ∃ p a v n, prefixOf z p i ∧ app z i a ∧ app w k v ∧
      reply s p v a r n ∧ ∀ x, agrees x r n → pick s x w p a := by
  obtain ⟨p,a,hp,hta,hza⟩ := Continue.off_turn h hg.1 hg.2 hi ho
  have hk' : nat k := by obtain ⟨_,he,_⟩ := hk; exact he.nat.1
  obtain ⟨W,T,hW,hT,g⟩ := show binary w from hw
  obtain ⟨v,hv,_⟩ := g.2 k ((hW.mem_iff k).mpr hk')
  obtain ⟨hob,hl,hprev⟩ := hth.past h hf hi hp
  have hd := hwin.admits h hs hp.1 hob hl ho ((hT v).mp (app_typed g hv).2) hr hprev
  obtain ⟨n,hn,hc⟩ := pick.valid h ((ht.2 p i a hp.1).mp hta) hw hp.1 hk hv hd
  exact ⟨p,a,v,n,hp,hza,hv,hn,hc⟩

theorem forces.throughAll (h : M ⊨ zf) {A s b r w z t : M}
    (hwin : forces A s b) (hs : strategy s) (hw : binary w) (hr : regularInput s r)
    (hz : baire z) (hf : onSide z s b) (ht : playsPick s r w t) (hg : againstSide z t b)
    (hop : openingFits s b r) : ∀ i, nat i → through z b r i := by
  have hd : (Set.univ : Set M).Definable₁ L {i | through z b r i} :=
    parameters (M := M) (n := 3) (k := 1)
      (dthrough (α := Fin 3 ⊕ Fin 1) (.inl 0) (.inl 1) (.inl 2) (.inr 0)) ![z,b,r]
  refine zf_induction h hd ?_ ?_
  · intro o ho
    refine ⟨fun j hj => (ho j hj).elim,?_⟩
    rintro ⟨_,e,_,⟨hb,_⟩|⟨_,he⟩⟩
    · exact hop z o hz ho hb (hf.1 hb)
    · exact (ho e he.self).elim
  intro i j hi ih hij
  change through z b r i at ih
  have step : safeAt z r i ∧ (owns b j → safeAt z r j) := by
    by_cases ho : owns b i
    · exact ⟨ih.2 ho,fun hj => (ho.alternate h hij hj).elim⟩
    obtain ⟨k,hk,_⟩ := position_unique h hi
    obtain ⟨p,a,v,n,hp,ha,_,hrp,_⟩ := hwin.action h hs hw hr hf ht hg hi hk ih ho
    obtain ⟨hsaf,_,hnext⟩ := hrp.realized h hs hz hf hp ha hi hij
    exact ⟨hsaf,hnext⟩
  refine ⟨fun k hk => ?_,step.2⟩
  rcases (hij k).mp hk with hki | rfl
  · exact ih.1 k hki
  · exact step.1

theorem forces.read (h : M ⊨ zf) {B s b r : M}
    (win : forces B s b) (hs : strategy s) (hr : regularInput s r)
    (fit : openingFits s b r) : mem r B ↔ ¬zero b := by
  obtain ⟨o,ho⟩ := zf_empty h
  obtain ⟨w,hw,_⟩ := zf_zeroBinary h ho
  obtain ⟨t,ht,pick⟩ := zf_pick (s := s) (r := r) h hw
  obtain ⟨z,hz,hf,hg⟩ : ∃ z, baire z ∧ onSide z s b ∧ againstSide z t b := by
    by_cases e : zero b
    · obtain ⟨z,hz,i,j⟩ := zf_play h hs ht
      exact ⟨z,hz,⟨fun _ => i,fun u => (u e).elim⟩,fun u => (u e).elim,fun _ => j⟩
    obtain ⟨z,hz,i,j⟩ := zf_play h ht hs
    exact ⟨z,hz,⟨fun u => (e u).elim,fun _ => j⟩,fun _ => i,fun u => (e u).elim⟩
  have safe := safeEverywhere h
    (win.throughAll h hs hw hr hz hf ⟨ht,pick⟩ hg fit)
  have leg : legal z := fun i ni => (safe i ni).1
  obtain ⟨_,v,_,hv,_,ew⟩ := leg.outcome h hz
  have result : writes z r v := by
    refine ⟨hr.1,hv,?_,ew⟩
    intro i ni
    obtain ⟨⟨p,n,c,hp,_⟩,agree⟩ := safe i ni
    exact ⟨p,n,c,hp,agree p n c hp⟩
  constructor
  · intro rb e
    rcases win.1 e z hz (hf.1 e) with ⟨_,_,i,a,b',_,bad⟩|⟨_,avoid⟩
    · exact bad (leg i (a.nat.2.2.succ h b'))
    exact avoid ⟨r,v,result,rb⟩
  intro e
  by_contra miss
  apply win.2 e z hz (hf.2 e)
  refine .inr ⟨leg,?_⟩
  rintro ⟨r',v',w',inside⟩
  obtain ⟨rfl,rfl⟩ := result.unique h hz w'
  exact miss inside

end IU846.Game
