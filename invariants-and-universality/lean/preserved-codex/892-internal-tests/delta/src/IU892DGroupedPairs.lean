import IU892DAvoidPrefix

/-! The diagonal walk is one-to-one. Every old budget index therefore
has a unique allocation to a cylinder group and a budget in that group. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000

open FirstOrder Language
namespace IU.SmallTests.Grouped
open Paste
universe u v
variable {M : Type u} [L.Structure M] {α : Type v}
variable {w c J F A B s t U H d f i j k n m a b x y z u E l r p q P G R S J' W K g h v C T D' : M}

open Pairing

theorem origin (hz : EmptySet z) (hop : OP q z z) (h : Diag p q z) : False := by
  obtain ⟨a,b,t,_,ht,⟨_,h⟩|⟨_,_,h⟩⟩ := h
  · exact hz b ((h.inj hop).1 ▸ BM.succ_hit ht)
  · exact hz b ((h.inj hop).2 ▸ BM.succ_hit ht)

theorem backward (Z : ZF M) (hz : EmptySet z) (h : Diag p q z) (h' : Diag r q z) :
    p = r := by
  obtain ⟨a,b,t,hp,ht,hq⟩ := h
  obtain ⟨a',b',t',hr,ht',hq'⟩ := h'
  rcases hq with ⟨e,h⟩ | ⟨i,hi,h⟩ <;> rcases hq' with ⟨e',h'⟩ | ⟨j,hj,h'⟩
  · subst a a'
    have et := (h'.inj h).1
    subst t'
    have eb := pred_eq Z ht' ht
    subst b'
    exact Z.uniqOp hp hr
  · exact (hz b' ((h'.inj h).2 ▸ BM.succ_hit ht')).elim
  · exact (hz b ((h.inj h').2 ▸ BM.succ_hit ht)).elim
  · obtain ⟨rfl,rfl⟩ := h.inj h'
    have ea := Pairing.succ_eq Z hj hi
    have eb := pred_eq Z ht' ht
    subst a' b'
    exact Z.uniqOp hp hr

theorem bijection (Z : ZF M) (hw : Omega w) :
    ∃ J, ListsPairs J w ∧ InjectiveOn J := by
  obtain ⟨d,hd⟩ := Z.product w w
  obtain ⟨z,hz,hzw⟩ := hw.1.1
  obtain ⟨J,hJ,hstart,hm⟩ := walk Z hw hz hzw hd
  have lists : ListsPairs J w := by
    refine ⟨hJ.1,fun q => ⟨fun ⟨_,h⟩ => (hd q).mp (hJ.range h),?_⟩⟩
    rintro ⟨a,b,ha,hb,hq⟩
    obtain ⟨j,p,hj,hp⟩ := covers Z hw hz hd hJ hstart hm a b ha hb
    exact ⟨j,Z.uniqOp hp hq ▸ hj⟩
  obtain ⟨o,ho,hop⟩ := hstart
  have prev (i j q : M) (hi : i ∈ₘ w) (hj : Succ j i) (hq : Get J j q) :
      ∃ p, Get J i p ∧ Diag p q z := by
    obtain ⟨p,hp⟩ := hJ.total hi
    obtain ⟨a,b,ha,_,e⟩ := (hd p).mp (hJ.range hp)
    obtain ⟨t,ht⟩ := Z.succ b
    have hx : ∃ q', Diag p q' z := by
      rcases cases_nat Z hw hz ha with h | ⟨c,_,hc⟩
      · obtain ⟨q',he⟩ := Z.op t z
        exact ⟨q',a,b,t,e,ht,.inl ⟨h,he⟩⟩
      · obtain ⟨q',he⟩ := Z.op c t
        exact ⟨q',a,b,t,e,ht,.inr ⟨c,hc,he⟩⟩
    obtain ⟨q',hdg⟩ := hx
    exact ⟨p,hp,hJ.single (hm i j p q' hp hj hdg) hq ▸ hdg⟩
  have zero (j : M) (hj : Get J j o) : j = z := by
    rcases cases_nat Z hw hz (hJ.1.domain hj) with h | ⟨i,hi,hs⟩
    · exact h
    · obtain ⟨_,_,h⟩ := prev i j o hi hs hj
      exact (origin hz hop h).elim
  refine ⟨J,lists,fun i j q hi hj => ?_⟩
  refine hw.induct Z (fun e => ∀ j q, Get (e (param J)) (e arg) q →
    Get (e (param J)) j q → e arg = j) ?_ ?_ ?_ i (hJ.1.domain hi) j q hi hj
  · apply D.all; apply D.all; apply D.imp; apply D.Get; apply D.imp; apply D.Get; apply D.eq
  · intro i hi j q hq hj
    have e := Z.uniqEmpty hi hz
    subst i
    have eq := hJ.single hq ho
    subst q
    exact (zero _ hj).symm
  · intro i k hi hk ih l q hq hl
    obtain ⟨p,hp,hpq⟩ := prev i k q hi hk hq
    rcases cases_nat Z hw hz (hJ.1.domain hl) with h | ⟨j,hj,hs⟩
    · subst l
      have eq := hJ.single hl ho
      subst q
      exact (origin hz hop hpq).elim
    · obtain ⟨r,hr,hrq⟩ := prev j l q hj hs hl
      have e := backward Z hz hrq hpq
      subst r
      have e' := ih j p hp hr
      subst j
      exact Pairing.succ_eq Z hk hs

theorem index_unique (Z : ZF M) (inj : InjectiveOn J)
    (h : PairAt J i j k) (h' : PairAt J n j k) : i = n := by
  obtain ⟨p,hp,ep⟩ := h
  obtain ⟨q,hq,eq⟩ := h'
  exact inj i n p hp (Z.uniqOp eq ep ▸ hq)

theorem build (Z : ZF M) (w : M) (P : Env2 M → Prop) (dP : D P)
    (tot : ∀ i, i ∈ₘ w → ∃! x, P (put i x)) :
    ∃ f, Graph f w ∧ ∀ i x, Get f i x → P (put i x) := by
  obtain ⟨v,hv⟩ := Z.repl w (fun i x => P (put i x)) dP.two tot
  obtain ⟨f,hf,h⟩ := Z.makeMap w v P dP (by
    intro i hi
    obtain ⟨x,hx,hu⟩ := tot i hi
    exact ⟨x,⟨(hv x).mpr ⟨i,hi,hx⟩,hx⟩,fun y hy => hu y hy.2⟩)
  exact ⟨f,hf.1,h⟩

#check bijection
#check build
#print axioms origin
#print axioms backward
#print axioms bijection
#print axioms index_unique
#print axioms build
end IU.SmallTests.Grouped
