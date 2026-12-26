import IU892DMeasureOpen
import IU892DPairDiagonal

/-! Interleave the two sequences of complements using the model's
own enumeration of pairs. Every output is a single open complement,
so the ambient set needs no additional hypothesis. -/

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1200000

open FirstOrder Language
namespace IU.SmallTests.DMeasure
universe u v
variable {M : Type u} [L.Structure M] {α : Type v}
variable {w c f g l r e k J p n a b : M}

def GapSource (J f g n b : M) : Prop :=
  ∃ q i t, Get J n q ∧ OP q i t ∧
    ((EmptySet t ∧ Get f i b) ∨ (¬ EmptySet t ∧ Get g i b))

theorem gapSourceD (J f g n b : α) :
    D fun x : α → M => GapSource (x J) (x f) (x g) (x n) (x b) := by
  unfold GapSource
  apply D.ex; apply D.ex; apply D.ex; apply D.conj; apply D.Get; apply D.conj; apply D.OP
  apply D.disj; apply D.conj; apply D.EmptySet; apply D.Get
  apply D.conj; apply D.neg; apply D.EmptySet; apply D.Get

theorem source_unique (hJ : MapTo J w p) (hf : Graph f w) (hg : Graph g w)
    (ha : GapSource J f g n a) (hb : GapSource J f g n b) : a = b := by
  obtain ⟨q,i,t,hq,eq,h⟩ := ha
  obtain ⟨q',i',t',hq',eq',h'⟩ := hb
  have he := hJ.single hq' hq
  subst q'
  obtain ⟨rfl,rfl⟩ := eq.inj eq'
  rcases h with ⟨hz,ha⟩ | ⟨hz,ha⟩ <;> rcases h' with ⟨hz',hb⟩ | ⟨hz',hb⟩
  · exact hf.2.2 i a b ha hb
  · exact (hz' hz).elim
  · exact (hz hz').elim
  · exact hg.2.2 i a b ha hb

theorem open_gap (Z : ZF M) (hw : Omega w) (hf : Graph f w) (hg : Graph g w)
    (hfu : SeqUnion l f w) (hgu : SeqUnion r g w) (hF : ∀ i b, Get f i b → Closed b c w)
    (hG : ∀ i b, Get g i b → Closed b c w) (he : DiffSet e c l) (hk : DiffSet k e r) :
    ∃ G, Graph G w ∧ (∀ i b, Get G i b → OpenIn b c w) ∧ MeetIn k c G w := by
  obtain ⟨p,J,hp,hJ,onto⟩ := Pairing.pairs Z hw
  obtain ⟨u,hu⟩ := Z.power c
  have source (n : M) (hn : n ∈ₘ w) : ∃ b, GapSource J f g n b := by
    obtain ⟨q,hq⟩ := hJ.total hn
    obtain ⟨i,t,hi,_,eq⟩ := (hp q).mp (hJ.range hq)
    by_cases hz : EmptySet t
    · obtain ⟨b,hb⟩ := hf.2.1 i hi
      exact ⟨b,q,i,t,hq,eq,.inl ⟨hz,hb⟩⟩
    · obtain ⟨b,hb⟩ := hg.2.1 i hi
      exact ⟨b,q,i,t,hq,eq,.inr ⟨hz,hb⟩⟩
  obtain ⟨G,hmap,hread⟩ := Z.makeMap w u (fun x =>
      ∃ b, GapSource (x (par J)) (x (par f)) (x (par g)) (x fstV) b ∧
        DiffSet (x sndV) (x (par c)) b)
    (by apply D.ex; apply D.conj; apply gapSourceD; apply D.DiffSet) (by
      intro n hn
      obtain ⟨b,hb⟩ := source n hn
      obtain ⟨v,hv⟩ := Z.diff c b
      refine ⟨v,⟨(hu v).mpr (fun x hx => ((hv x).mp hx).1),b,hb,hv⟩,?_⟩
      rintro v' ⟨_,b',hb',hv'⟩
      have eq : b' = b := source_unique hJ hf hg hb' hb
      subst b'
      exact Z.ext fun x => (hv' x).trans (hv x).symm)
  change ∀ n v, Get G n v → ∃ b, GapSource J f g n b ∧ DiffSet v c b at hread
  refine ⟨G,hmap.1,?_,fun x => ?_⟩
  · intro n v hv
    obtain ⟨b,⟨_,i,_,_,_,ht⟩,hd⟩ := hread n v hv
    have closed : Closed b c w :=
      ht.elim (fun h => hF i b h.2) (fun h => hG i b h.2)
    obtain ⟨_,s,hs,hop⟩ := closed
    have eq : s = v := Z.ext fun x => (hs x).trans (hd x).symm
    exact eq ▸ hop
  rw [hk x,he x]
  constructor
  · rintro ⟨⟨hxc,hxl⟩,hxr⟩
    refine ⟨hxc,fun n v _ hv => ?_⟩
    obtain ⟨b,⟨_,i,_,_,_,ht⟩,hd⟩ := hread n v hv
    refine (hd x).mpr ⟨hxc,fun hxb => ?_⟩
    rcases ht with ⟨_,hi⟩ | ⟨_,hi⟩
    · exact hxl ((hfu x).mpr ⟨i,b,hf.domain hi,hi,hxb⟩)
    · exact hxr ((hgu x).mpr ⟨i,b,hg.domain hi,hi,hxb⟩)
  · rintro ⟨hxc,h⟩
    have avoid (i t b : M) (hi : i ∈ₘ w) (ht : t ∈ₘ w)
        (side : (EmptySet t ∧ Get f i b) ∨ (¬ EmptySet t ∧ Get g i b)) : ¬ x ∈ₘ b := by
      obtain ⟨q,eq⟩ := Z.op i t
      obtain ⟨n,hn⟩ := onto q (hp.get hi ht eq)
      have hnw := hJ.1.domain hn
      obtain ⟨v,hv⟩ := hmap.total hnw
      obtain ⟨b',hb',hd⟩ := hread n v hv
      have eb : b' = b := source_unique hJ hf hg hb' ⟨q,i,t,hn,eq,side⟩
      subst b'
      exact ((hd x).mp (h n v hnw hv)).2
    obtain ⟨z,hz,hzw⟩ := hw.1.1
    refine ⟨⟨hxc,?_⟩,?_⟩
    · intro hxl
      obtain ⟨i,b,hi,hb,hxb⟩ := (hfu x).mp hxl
      exact avoid i z b hi hzw (.inl ⟨hz,hb⟩) hxb
    · intro hxr
      obtain ⟨i,b,hi,hb,hxb⟩ := (hgu x).mp hxr
      obtain ⟨o,ho⟩ := Z.succ z
      exact avoid i o b hi (hw.1.2 z o hzw ho)
        (.inr ⟨fun h₀ => h₀ z ((ho z).mpr (.inr rfl)),hb⟩) hxb

#check open_gap
#print axioms gapSourceD
#print axioms source_unique
#print axioms open_gap
end IU.SmallTests.DMeasure
