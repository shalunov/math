import IU822Direct
import IU822OpenLookup

namespace IU822Internal
open FirstOrder FirstOrder.Language Oracle StrategyCoding DiagProb OpenRead
universe u
variable {M : Type u} [L.Structure M]

def realRead (z i a : M) : Prop :=
  ∃ p n b, blockAt z i p n b ∧ app p i a

def witnessRead (z k b : M) : Prop :=
  ∃ e i p n, add k k e ∧ succ e i ∧ blockAt z i p n b

def realReadGraph (z i q : M) : Prop :=
  ∃ a, orderedPair q i a ∧ realRead z i a

def witnessReadGraph (z k q : M) : Prop :=
  ∃ b, orderedPair q k b ∧ witnessRead z k b

def blockChain (z j : M) : Prop :=
  ∀ i, mem i j → ∀ p n b q m c, blockAt z i p n b → blockAt z j q m c → longer p n q m

def legal (z : M) : Prop := ∀ i, nat i → blockLegal z i

end IU822Internal


namespace IU822Internal.Code
universe u
variable {α : Type} {M : Type u} [L.Structure M]
open Oracle StrategyCoding DiagProb OpenRead

theorem drealRead (z i a : α) :
    Expressible (M := M) (fun valuation => realRead (valuation z) (valuation i) (valuation a)) :=
  dex (dex (dex (dand (dblockAt (.inl (.inl (.inl z))) (.inl (.inl (.inl i))) (.inl (.inl (.inr ()))) (.inl (.inr ())) (.inr ())) (dapp (.inl (.inl (.inr ()))) (.inl (.inl (.inl i))) (.inl (.inl (.inl a)))))))

theorem dwitnessRead (z k b : α) :
    Expressible (M := M) (fun valuation => witnessRead (valuation z) (valuation k) (valuation b)) :=
  dex (dex (dex (dex (dand (dadd (.inl (.inl (.inl (.inl k)))) (.inl (.inl (.inl (.inl k)))) (.inl (.inl (.inl (.inr ()))))) (dand (dsucc (.inl (.inl (.inl (.inr ())))) (.inl (.inl (.inr ())))) (dblockAt (.inl (.inl (.inl (.inl z)))) (.inl (.inl (.inr ()))) (.inl (.inr ())) (.inr ()) (.inl (.inl (.inl (.inl b))))))))))

theorem drealReadGraph (z i q : α) :
    Expressible (M := M) (fun valuation => realReadGraph (valuation z) (valuation i) (valuation q)) :=
  dex (dand (dorderedPair (.inl q) (.inl i) (.inr ())) (drealRead (.inl z) (.inl i) (.inr ())))

theorem dwitnessReadGraph (z k q : α) :
    Expressible (M := M) (fun valuation => witnessReadGraph (valuation z) (valuation k) (valuation q)) :=
  dex (dand (dorderedPair (.inl q) (.inl k) (.inr ())) (dwitnessRead (.inl z) (.inl k) (.inr ())))

theorem dblockChain (z j : α) :
    Expressible (M := M) (fun valuation => blockChain (valuation z) (valuation j)) :=
  dall (dimp (dmem (.inr ()) (.inl j)) (dall (dall (dall (dall (dall (dall (dimp (dblockAt (.inl (.inl (.inl (.inl (.inl (.inl (.inl z))))))) (.inl (.inl (.inl (.inl (.inl (.inl (.inr ()))))))) (.inl (.inl (.inl (.inl (.inl (.inr ())))))) (.inl (.inl (.inl (.inl (.inr ()))))) (.inl (.inl (.inl (.inr ()))))) (dimp (dblockAt (.inl (.inl (.inl (.inl (.inl (.inl (.inl z))))))) (.inl (.inl (.inl (.inl (.inl (.inl (.inl j))))))) (.inl (.inl (.inr ()))) (.inl (.inr ())) (.inr ())) (dlonger (.inl (.inl (.inl (.inl (.inl (.inr ())))))) (.inl (.inl (.inl (.inl (.inr ()))))) (.inl (.inl (.inr ()))) (.inl (.inr ()))))))))))))

theorem dlegal (z : α) :
    Expressible (M := M) (fun valuation => legal (valuation z)) :=
  dall (dimp (dnat (.inr ())) (dblockLegal (.inl z) (.inr ())))

end IU822Internal.Code

namespace IU822Internal
open FirstOrder FirstOrder.Language Oracle StrategyCoding DiagProb Code OpenRead
universe u
variable {M : Type u} [L.Structure M]


theorem blockAt.unique (h : M ⊨ zf) {z i p n b q m c : M} (hz : baire z)
    (hp : blockAt z i p n b) (hq : blockAt z i q m c) : p = q ∧ n = m ∧ b = c := by
  obtain ⟨_,_,gz⟩ := hz
  obtain ⟨u,r,he,hr,hi⟩ := hp.2.2.2
  obtain ⟨v,t,he',hr',hi'⟩ := hq.2.2.2
  have e := app_unique gz hi hi'
  subst t
  obtain ⟨rfl,rfl⟩ := hr.inj h hr'
  have ep := he.inj h he'
  subst q
  exact ⟨rfl,history_length h hp.1.1 hq.1.1,rfl⟩

theorem shortBits.length {p n : M} (hp : shortBits p n) : nat n := by
  obtain ⟨w,hw,hn,_⟩ := hp.1
  exact ⟨w,hw,hn⟩

theorem shortBits.at_index {p n i : M} (hp : shortBits p n) (hi : mem i n) :
    ∃! b, app p i b := by
  obtain ⟨_,_,_,g⟩ := hp.1
  exact g.2 i hi

theorem legal.ordered (h : M ⊨ zf) {z j : M} (hz : baire z) (hl : legal z)
    (hj : nat j) : blockChain z j := by
  have hd : (Set.univ : Set M).Definable₁ L {j | blockChain z j} :=
    parameters (M := M) (n := 1) (k := 1)
      (dblockChain (α := Fin 1 ⊕ Fin 1) (.inl 0) (.inr 0)) ![z]
  refine zf_induction h hd ?_ ?_ j hj
  · exact fun _ he i hi => (he i hi).elim
  intro k l hk ih hs i hi p n b q m c hp hq
  obtain ⟨q',m',c',hq',prev⟩ := hl l (hk.succ h hs)
  obtain ⟨rfl,rfl,rfl⟩ := blockAt.unique h hz hq hq'
  obtain ⟨u,d,a,hu,he⟩ := prev k hk hs
  rcases (hs i).mp hi with hi | hi
  · have hk' := ih i hi p n b u d a hp hu
    exact ⟨hq.1.length.transitive h d n he.1 hk'.1,
      fun t ht v => (hk'.2 t ht v).trans
        (he.2 t (hu.1.length.transitive h n t hk'.1 ht) v)⟩
  · subst i
    obtain ⟨rfl,rfl,rfl⟩ := blockAt.unique h hz hp hu
    exact he


theorem legal.binary_reads (h : M ⊨ zf) {z : M} (hz : baire z) (hl : legal z) :
    ∃ r w, binary r ∧ binary w ∧ (∀ i a, nat i → (app r i a ↔ realRead z i a)) ∧
      ∀ k b, nat k → (app w k b ↔ witnessRead z k b) := by
  obtain ⟨W,hW⟩ := zf_omega h
  obtain ⟨T,hT⟩ := zf_isTwo h
  have hrdef : (Set.univ : Set M).Definable₂ L {p | realReadGraph z p.1 p.2} :=
    parameters (M := M) (n := 1) (k := 2)
      (drealReadGraph (α := Fin 1 ⊕ Fin 2) (.inl 0) (.inr 0) (.inr 1)) ![z]
  have hwdef : (Set.univ : Set M).Definable₂ L {p | witnessReadGraph z p.1 p.2} :=
    parameters (M := M) (n := 1) (k := 2)
      (dwitnessReadGraph (α := Fin 1 ⊕ Fin 2) (.inl 0) (.inr 0) (.inr 1)) ![z]
  have rtotal : ∀ i, mem i W → ∃! a, realRead z i a := by
    intro i hi
    obtain ⟨p,n,b,hp,_⟩ := hl i ((hW.mem_iff _).mp hi)
    obtain ⟨a,ha,hua⟩ := hp.1.at_index hp.2.1
    refine ⟨a,⟨p,n,b,hp,ha⟩,?_⟩
    rintro c ⟨q,m,e,hq,hc⟩
    obtain ⟨rfl,rfl,rfl⟩ := blockAt.unique h hz hp hq
    exact hua _ hc
  have wtotal : ∀ k, mem k W → ∃! b, witnessRead z k b := by
    intro k hk
    have hk' := (hW.mem_iff _).mp hk
    obtain ⟨e,he⟩ := zf_add h hk' hk'
    obtain ⟨i,hi⟩ := zf_succ h e
    obtain ⟨p,n,b,hp,_⟩ := hl i (he.nat.2.2.succ h hi)
    refine ⟨b,⟨e,i,p,n,he,hi,hp⟩,?_⟩
    rintro c ⟨f,j,q,m,hf,hj,hq⟩
    have ee := zf_add_unique h he hf
    subst f
    have ei := zf_succ_unique h hi hj
    subst j
    exact (blockAt.unique h hz hq hp).2.2
  obtain ⟨r,gr,er⟩ := CodeChoice.replaceGraph h W T (realRead z) hrdef rtotal (by
    rintro _ _ _ ⟨_,_,_,hp,ha⟩
    exact (hT _).mpr (hp.1.2 _ _ ha))
  obtain ⟨w,gw,ew⟩ := CodeChoice.replaceGraph h W T (witnessRead z) hwdef wtotal (by
    rintro _ _ _ ⟨_,_,_,_,_,_,hp⟩
    exact (hT _).mpr hp.2.2.1)
  exact ⟨r,w,⟨W,T,hW,hT,gr⟩,⟨W,T,hW,hT,gw⟩,
    fun i a hi => er i a ((hW.mem_iff i).mpr hi),
    fun k b hk => ew k b ((hW.mem_iff k).mpr hk)⟩


theorem legal.outcome (h : M ⊨ zf) {z : M} (hz : baire z) (hl : legal z) :
    ∃ r w, writes z r w := by
  obtain ⟨r,w,hr,hw,er,ew⟩ := hl.binary_reads h hz
  refine ⟨r,w,hr,hw,?_,?_⟩
  · intro i hi
    obtain ⟨p,n,b,hp,_⟩ := hl i hi
    refine ⟨p,n,b,hp,hp.1.1,?_⟩
    intro j hj a
    have hn := hp.1.length
    have hj' := hn.mem_nat h _ hj
    obtain ⟨q,m,c,hq,_⟩ := hl j hj'
    have eq : app p j a ↔ app q j a := by
      rcases compare_nat h hi hj' with hji | hji | hji
      · exact ((hl.ordered h hz hi j hji q m c p n b hq hp).2 j hq.2.1 a).symm
      · subst j
        obtain ⟨rfl,rfl,rfl⟩ := blockAt.unique h hz hp hq
        exact Iff.rfl
      · exact (hl.ordered h hz hj' i hji p n b q m c hp hq).2 j hj a
    rw [er _ _ hj',eq]
    refine ⟨fun ha => ⟨q,m,c,hq,ha⟩,?_⟩
    rintro ⟨u,d,f,hu,ha⟩
    obtain ⟨rfl,rfl,rfl⟩ := blockAt.unique h hz hq hu
    exact ha
  · intro k hk
    obtain ⟨e,he⟩ := zf_add h hk hk
    obtain ⟨i,hi⟩ := zf_succ h e
    obtain ⟨p,n,b,hp,_⟩ := hl i (he.nat.2.2.succ h hi)
    exact ⟨e,i,p,n,b,he,hi,hp,(ew k b hk).mpr ⟨e,i,p,n,he,hi,hp⟩⟩

theorem writes.unique (h : M ⊨ zf) {z r w r' w' : M}
    (hz : baire z) (hw : writes z r w) (hw' : writes z r' w') : r = r' ∧ w = w' := by
  constructor
  · apply SplitProof.binary_ext h hw.1 hw'.1
    intro i hi a
    obtain ⟨p,n,b,hp,hpr⟩ := hw.2.2.1 i hi
    obtain ⟨q,m,c,hq,hqr⟩ := hw'.2.2.1 i hi
    obtain ⟨rfl,rfl,rfl⟩ := blockAt.unique h hz hp hq
    exact (hpr.2 _ hp.2.1 a).symm.trans (hqr.2 _ hp.2.1 a)
  · apply SplitProof.binary_ext h hw.2.1 hw'.2.1
    intro k hk a
    obtain ⟨e,i,p,n,b,he,hi,hp,hb⟩ := hw.2.2.2 k hk
    obtain ⟨f,j,q,m,c,hf,hj,hq,hc⟩ := hw'.2.2.2 k hk
    have ee := zf_add_unique h he hf
    subst f
    have ei := zf_succ_unique h hi hj
    subst j
    obtain ⟨rfl,rfl,rfl⟩ := blockAt.unique h hz hp hq
    exact CodeChoice.eq_move (hw.2.1.baire h) (hw'.2.1.baire h) hb hc a

theorem categoryII_result (h : M ⊨ zf) {A z r w : M}
    (hz : baire z) (hl : legal z) (hwon : ¬ categoryI A z) (hw : writes z r w) :
    winningCode A r w := by
  by_contra hfail
  refine hwon (.inr ⟨hl,?_⟩)
  rintro ⟨r',w',hw',hwin⟩
  obtain ⟨rfl,rfl⟩ := hw.unique h hz hw'
  exact hfail hwin

end IU822Internal
