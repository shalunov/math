import IU822Round
import IU822Density

namespace IU822Internal
open FirstOrder FirstOrder.Language Oracle StrategyCoding DiagProb CodeChoice JoinProof OpenRead
universe u
variable {M : Type u} [L.Structure M]

def playsPick (s r w t : M) : Prop :=
  strategy t ∧ ∀ p i a, history p i → (app t p a ↔ pick s r w p a)
end IU822Internal


namespace IU822Internal.Code
universe u
variable {α : Type} {M : Type u} [L.Structure M]
open Oracle StrategyCoding DiagProb CodeChoice JoinProof OpenRead

theorem dplaysPick (s r w t : α) :
    Expressible (M := M) (fun valuation => playsPick (valuation s) (valuation r) (valuation w) (valuation t)) :=
  dand (dstrategy t) (dall (dall (dall (dimp (dhistory (.inl (.inl (.inr ()))) (.inl (.inr ()))) (diff (dapp (.inl (.inl (.inl t))) (.inl (.inl (.inr ()))) (.inr ())) (dpick (.inl (.inl (.inl s))) (.inl (.inl (.inl r))) (.inl (.inl (.inl w))) (.inl (.inl (.inr ()))) (.inr ())))))))

end IU822Internal.Code

namespace IU822Internal
open FirstOrder FirstOrder.Language Oracle StrategyCoding DiagProb Code CodeChoice JoinProof OpenRead
universe u
variable {M : Type u} [L.Structure M]

theorem reply.realized (h : M ⊨ zf) {s b z p v a r n i j : M}
    (hr : reply s p v a r n) (hs : strategy s) (hz : baire z) (hf : onSide z s b)
    (hp : prefixOf z p i) (ha : app z i a) (hi : nat i) (hij : succ i j) :
    safeAt z r i ∧ (∃ u l, blockAt z i u l v) ∧ (owns b j → safeAt z r j) := by
  obtain ⟨y,i',j',q,d,u,l,t,c,hy,hyp,hij',hya,hli,hu,hq,hd,hyd,hlj,ht,hpr⟩ := hr
  have ei := length_unique h hyp.1 hp.1
  subst i'
  have ej := zf_succ_unique h hij' hij
  subst j'
  have he : agrees y z i := agrees_trans (agrees_symm hyp.2) hp.2
  have hai := hy.sameAt hz hya ha
  have hu' : blockAt z i u l v := hu.transfer (fun x => (hai x).mp)
  have hru : prefixOf r u l := by
    obtain ⟨t',n',c',ht',hprev⟩ := hlj
    obtain ⟨rfl,rfl,_⟩ := ht'.unique h hy ht
    obtain ⟨u',l',v',hu'',hl⟩ := hprev i hi hij
    obtain ⟨rfl,rfl,_⟩ := hu''.unique h hy hu
    exact ⟨hu''.1.1,fun k hk x => (hl.2 k hk x).trans
      (hpr.2 k (ht'.1.length.transitive h _ k hl.1 hk) x)⟩
  refine ⟨safeAt.mk h hz (hli.transfer he (fun x => (hai x).mp)) hu' hru,⟨u,l,hu'⟩,?_⟩
  intro own
  have he' : agrees y z j := by
    intro k hk
    rcases (hij k).mp hk with hki | rfl
    · exact he k hki
    · exact hai
  obtain ⟨q',d',hq',hd',hzd'⟩ := Continue.on_turn h hf.1 hf.2 own
  have eq := prefix_eq h he' hq hq'
  subst q'
  have ed := (hs.eval hq.1).unique hd' hd
  subst d'
  have had := hy.sameAt hz hyd hzd'
  exact safeAt.mk h hz (hlj.transfer he' (fun x => (had x).mp))
    (ht.transfer (fun x => (had x).mp)) hpr

theorem through.action (h : M ⊨ zf) {A s b r w z t i k : M}
    (hwin : categoryWins A s b) (hs : strategy s) (hw : binary w) (hr : regularInput s r)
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

theorem zf_through (h : M ⊨ zf) {A s b r w z t : M}
    (hwin : categoryWins A s b) (hs : strategy s) (hw : binary w) (hr : regularInput s r)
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
    obtain ⟨p,a,v,n,hp,ha,_,hrp,_⟩ := ih.action h hwin hs hw hr hf ht hg hi hk ho
    obtain ⟨hsaf,_,hnext⟩ := hrp.realized h hs hz hf hp ha hi hij
    exact ⟨hsaf,hnext⟩
  refine ⟨fun k hk => ?_,step.2⟩
  rcases (hij k).mp hk with hki | rfl
  · exact ih.1 k hki
  · exact step.1

end IU822Internal
