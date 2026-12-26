import IU844Coding
namespace IU844
universe u
variable {M : Type u} [L.Structure M]
variable {w n m z a b D s t i j x y H : M}
set_option maxHeartbeats 12200000

theorem Push.read (h : Push w D s z i x y) (ms : Maps s a w) (hi : i ∈ᵐ a) :
    ∃ k, App s i k ∧ PairCode w D k x y := by
  obtain ⟨k,hk,p⟩ := h
  exact ⟨k,hk.resolve_right (fun h => h.2 (ms.1.total hi)),p⟩

theorem Numbered.inj (hs : Numbered w D z n s x) (ht : Numbered w D z m t x)
    (zf : ZF M) (hw : Omega w) (hd : DoubleRun w D) (hz : EmptySet z)
    (hn : n ∈ᵐ w) (hm : m ∈ᵐ w) : s = t := by
  let P := fun i => ∀ j k, j ∈ᵐ w → Sub i n → Sub j m →
    Iter w z (Push w D s z) i k → Iter w z (Push w D t z) j k →
    i = j ∧ PrefixEq s t i
  have ds : Internal₃ (Push w D s z) := fun hi ha hb => FO.push w D z (FO.const _) hi ha hb
  have dt : Internal₃ (Push w D t z) := fun hi ha hb => FO.push w D z (FO.const _) hi ha hb
  have di : Internal₂ (Iter w z (Push w D s z)) := FO.iter w z ds
  have dj : Internal₂ (Iter w z (Push w D t z)) := FO.iter w z dt
  have dp : PredD (fun v : Fin 1 → M => P (v 0)) := by
    unfold P Sub
    repeat' first | apply di | apply dj | apply FO.pref | in_step
  have induction : ∀ i, i ∈ᵐ w → P i := by
    refine zf.inductionOn hw P dp ?_ ?_
    · intro i e j k hj _ sj is' jt
      obtain rfl := is'.zero e
      rcases zf.naturalCases hw hj with e'|⟨l,hl,u⟩
      · exact ⟨zf.emptyUnique e e',fun a ha => absurd ha (e a)⟩
      · obtain ⟨v,hv,p⟩ := jt.prev zf hw hl u
        obtain ⟨_,_,p'⟩ := p.read ht.1 (sj l u.mem)
        exact absurd hz (p'.notZero zf hw hd hv.value)
    · intro i i' hi si ih j k hj sub sj is' jt
      obtain ⟨v,hv,p⟩ := is'.prev zf hw hi si
      obtain ⟨u,hu,pu⟩ := p.read hs.1 (sub i si.mem)
      rcases zf.naturalCases hw hj with e|⟨l,hl,sl⟩
      · exact absurd (jt.zero e).symm (fun q => pu.notZero zf hw hd hv.value (q ▸ hz))
      · obtain ⟨v',hv',p'⟩ := jt.prev zf hw hl sl
        obtain ⟨u',hu',pu'⟩ := p'.read ht.1 (sj l sl.mem)
        obtain ⟨rfl,rfl⟩ := pu.injective pu' zf hw hd hv.value hv'.value
        obtain ⟨rfl,ep⟩ := ih l v hl (si.sub.trans sub) (sl.sub.trans sj) hv hv'
        refine ⟨zf.succUnique si sl,?_⟩
        intro a ha b
        rcases (si a).1 ha with h|rfl
        · exact ep a h b
        · exact ⟨fun r => hs.1.1.unique hu r ▸ hu',fun r => ht.1.1.unique hu' r ▸ hu⟩
  obtain ⟨rfl,eq⟩ := induction n hn m x hm (.refl _) (.refl _) hs.2 ht.2
  exact zf.graph_ext hs.1.1 ht.1.1 eq

theorem ZF.historyCode (zf : ZF M) (hw : Omega w) (hd : DoubleRun w D)
    (hist : Histories w H) :
    ∃ code, Maps code H w ∧ InjectiveGraph code := by
  obtain ⟨z,hz,_⟩ := hw.1.1
  let R := fun s k => ∃ n, n ∈ᵐ w ∧ Numbered w D z n s k
  have dR : Internal₂ R := by
    intro α v u hv hu
    unfold R
    repeat' first | apply FO.numbered | in_step
  have tt : ∀ s, s ∈ᵐ H → ∃! k, R s k := by
    intro s h
    obtain ⟨n,hn,ms⟩ := (hist s).1 h
    obtain ⟨k,hk,un⟩ := ms.numbered zf hw hd hz hn
    refine ⟨k,⟨n,hn,hk⟩,?_⟩
    rintro l ⟨m,_,hl⟩
    obtain rfl := zf.extSub (ms.1.sameDomain hl.1.1) (hl.1.1.sameDomain ms.1)
    exact un l hl
  obtain ⟨f,hf,rep⟩ := zf.graphOf R H dR tt
  refine ⟨f,⟨hf,?_⟩,?_⟩
  · intro s k _ app
    obtain ⟨_,n,_,h⟩ := (rep s k).1 app
    exact h.2.value
  · intro s t k cs ct
    obtain ⟨_,n,hn,hs⟩ := (rep s k).1 cs
    obtain ⟨_,m,hm,ht⟩ := (rep t k).1 ct
    exact hs.inj ht zf hw hd hz hn hm

end IU844
