import IU892DScripts
import IU892DPairIter

/-! At stage i choose the least internal code of an extension avoiding
the i-th nowhere dense set and already specifying the i-th bit. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000

open FirstOrder Language
namespace IU.SmallTests.BaireCat
universe u v
variable {M : Type u} [L.Structure M] {α : Type v}
variable {w c W F A s t R d f i j k n a b x y z p q : M}

def Can (W F i j k : M) : Prop :=
  ∃ s t b, Get W j s ∧ Get W k t ∧ Get F i b ∧ Sub s t ∧
    (∃ a, Get t i a) ∧ ∀ x, x ∈ₘ b → ¬ Sub t x

theorem canD (W F i j k : α) :
    D fun e : α → M => Can (e W) (e F) (e i) (e j) (e k) := by
  unfold Can
  apply D.ex; apply D.ex; apply D.ex
  apply D.conj; apply D.Get; apply D.conj; apply D.Get; apply D.conj; apply D.Get
  apply D.conj; apply D.sub; apply D.conj; apply D.ex; apply D.Get
  apply D.all; apply D.imp; apply D.atom; apply D.neg; apply D.sub

def First (W F i j k : M) : Prop :=
  Can W F i j k ∧ ∀ l, l ∈ₘ k → ¬ Can W F i j l

def Next (W F p q : M) : Prop :=
  ∃ i j i' k, OP p i j ∧ OP q i' k ∧ Succ i' i ∧ First W F i j k

theorem nextD (W F p q : α) :
    D fun e : α → M => Next (e W) (e F) (e p) (e q) := by
  unfold Next First
  apply D.ex; apply D.ex; apply D.ex; apply D.ex
  apply D.conj; apply D.OP; apply D.conj; apply D.OP; apply D.conj; apply D.Succ
  apply D.conj; apply canD; apply D.all; apply D.imp; apply D.atom; apply D.neg; apply canD

theorem choose_first (Z : ZF M) (hw : Omega w) (hW : Graph W w)
    (hWr : ∀ s, (∃ i, Get W i s) ↔ Word s w) (hF : Graph F w)
    (hn : ∀ i b, Get F i b → Nowhere b c w) (hi : i ∈ₘ w) (hj : j ∈ₘ w) :
    ∃ k, k ∈ₘ w ∧ First W F i j k := by
  obtain ⟨s,hs⟩ := hW.2.1 j hj
  obtain ⟨b,hb⟩ := hF.2.1 i hi
  obtain ⟨u,hu,hsu,hav⟩ := (hn i b hb).2 s ((hWr s).mp ⟨j,hs⟩)
  obtain ⟨t,ht,hut,hget⟩ := BM.lengthen Z hw hu hi
  obtain ⟨k,hk⟩ := (hWr t).mpr ht
  have seed : Can W F i j k :=
    ⟨s,t,b,hs,hk,hb,BM.sub_trans hsu hut,hget,fun x hx htx => hav x hx (BM.sub_trans hut htx)⟩
  obtain ⟨v,hv⟩ := Z.cut w (fun e =>
    Can (e (param W)) (e (param F)) (e (param i)) (e (param j)) (e arg)) (by apply canD)
  change ∀ l, l ∈ₘ v ↔ l ∈ₘ w ∧ Can W F i j l at hv
  obtain ⟨m,hm,hmin⟩ := Z.foundation v ⟨k,(hv k).mpr ⟨hW.domain hk,seed⟩⟩
  obtain ⟨hmw,hcan⟩ := (hv m).mp hm
  exact ⟨m,hmw,hcan,fun l hl h => hmin l hl ((hv l).mpr ⟨hw.closed Z hmw _ hl,h⟩)⟩

theorem first_unique (Z : ZF M) (hw : Omega w) (hW : Graph W w)
    (ha : First W F i j a) (hb : First W F i j b) : a = b := by
  obtain ⟨_,_,_,_,ea,_⟩ := id ha.1
  obtain ⟨_,_,_,_,eb,_⟩ := id hb.1
  rcases hw.trichotomy Z (hW.domain ea) (hW.domain eb) with h | h | h
  · exact (hb.2 a h ha.1).elim
  · exact h
  · exact (ha.2 b h hb.1).elim

theorem step_map (Z : ZF M) (hw : Omega w) (hW : Graph W w)
    (hWr : ∀ s, (∃ i, Get W i s) ↔ Word s w) (hF : Graph F w)
    (hn : ∀ i b, Get F i b → Nowhere b c w) (hd : ProductOf d w w) :
    ∃ f, MapTo f d d ∧ ∀ p q, Get f p q → Next W F p q := by
  refine Z.makeMap d d (fun e => Next (e (par W)) (e (par F)) (e fstV) (e sndV))
    (by apply nextD) ?_
  intro p hp
  obtain ⟨i,j,hi,hj,hop⟩ := (hd p).mp hp
  obtain ⟨k,hk,hfirst⟩ := choose_first Z hw hW hWr hF hn hi hj
  obtain ⟨n,hs⟩ := Z.succ i
  obtain ⟨q,hq⟩ := Z.op n k
  refine ⟨q,⟨hd.get (hw.1.2 i n hi hs) hk hq,i,j,n,k,hop,hq,hs,hfirst⟩,?_⟩
  rintro r ⟨_,i',j',n',k',hop',hr,hs',hfirst'⟩
  obtain ⟨rfl,rfl⟩ := hop.inj hop'
  have e := BM.succ_eq Z hs' hs
  have e' := first_unique Z hw hW hfirst' hfirst
  subst n' k'
  exact Z.uniqOp hr hq

#check step_map
#print axioms canD
#print axioms nextD
#print axioms choose_first
#print axioms first_unique
#print axioms step_map
end IU.SmallTests.BaireCat
