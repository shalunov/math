import IU892MCategory
import IU892DEnvelopeCodes

/-! Approximate a closed set joined to an internal countable union
of closed sets by the increasing sequence of finite closed unions. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1000000

open FirstOrder Language
namespace IU.SmallTests
universe u
variable {M : Type u} [L.Structure M]

namespace DMeasure
variable {w c A a b t n f l u : M}

theorem Closed.join (Z : ZF M) (hw : Omega w) (hc : CantorSpace c w)
    (ha : Closed a c w) (hb : Closed b c w) (ht : JoinSet t a b) : Closed t c w := by
  obtain ⟨ha,u,hu,huo⟩ := ha
  obtain ⟨hb,v,hv,hvo⟩ := hb
  obtain ⟨r,hr⟩ := Z.diff c t
  refine ⟨fun x hx => ((ht x).mp hx).elim (ha x) (hb x),r,hr,fun x h => ((hr x).mp h).1,?_⟩
  intro x hx
  obtain ⟨hxc,hxt⟩ := (hr x).mp hx
  have hxu := (hu x).mpr ⟨hxc,fun h => hxt ((ht x).mpr (.inl h))⟩
  have hxv := (hv x).mpr ⟨hxc,fun h => hxt ((ht x).mpr (.inr h))⟩
  obtain ⟨s,hs,hsx,hsu⟩ := huo.2 x hxu
  obtain ⟨p,hp,hpx,hpv⟩ := hvo.2 x hxv
  have both : ∃ q, Word q w ∧ Sub q x ∧ Sub s q ∧ Sub p q := by
    rcases BM.word_compare Z hw hs hp with h | h | h
    · exact ⟨p,hp,hpx,h,BM.sub_refl p⟩
    · exact ⟨s,hs,hsx,BM.sub_refl s,h⟩
    · obtain ⟨_,_,hc⟩ := hc
      exact (h x ((hc x).mp hxc).1.2.2 hsx hpx).elim
  obtain ⟨q,hq,hqx,hsq,hpq⟩ := both
  refine ⟨q,hq,hqx,fun y hy hqy => (hr y).mpr ⟨hy,fun hyt => ?_⟩⟩
  rcases (ht y).mp hyt with h | h
  · exact ((hu y).mp (hsu y hy (BM.sub_trans hsq hqy))).2 h
  · exact ((hv y).mp (hpv y hy (BM.sub_trans hpq hqy))).2 h

def Stage (t b f n : M) : Prop :=
  ∀ x, x ∈ₘ t ↔ x ∈ₘ b ∨ ∃ k a, k ∈ₘ n ∧ Get f k a ∧ x ∈ₘ a

theorem stageD {α : Type*} (t b f n : α) :
    D fun v : α → M => Stage (v t) (v b) (v f) (v n) := by
  unfold Stage
  apply D.all; apply D.iff; apply D.atom; apply D.disj; apply D.atom
  apply D.ex; apply D.ex; apply D.conj; apply D.atom; apply D.conj; apply D.Get; apply D.atom

theorem stage_closed (Z : ZF M) (hw : Omega w) (hc : CantorSpace c w)
    (hf : Graph f w) (h : ∀ k a, Get f k a → Closed a c w)
    (hb : Closed b c w) (hn : n ∈ₘ w) :
    ∃ t, Closed t c w ∧ Stage t b f n := by
  refine hw.induct Z (fun e => ∃ t, Closed t (e (param c)) (e (param w)) ∧
    Stage t (e (param b)) (e (param f)) (e arg))
    (by apply D.ex; apply D.conj; apply closedD; apply stageD) ?_ ?_ n hn
  · intro z hz
    refine ⟨b,hb,fun x => ⟨Or.inl,?_⟩⟩
    rintro (hx | ⟨k,_,hk,_⟩)
    · exact hx
    · exact (hz k hk).elim
  · rintro i j hi hj ⟨t,ht,hstage⟩
    obtain ⟨a,ha⟩ := hf.2.1 i hi
    obtain ⟨u,hu⟩ := Z.join t a
    refine ⟨u,Closed.join Z hw hc ht (h i a ha) hu,?_⟩
    change Stage u b f j
    change Stage t b f i at hstage
    intro x
    rw [hu x,hstage x]
    constructor
    · rintro ((hx | ⟨k,v,hk,hv,hx⟩) | hx)
      · exact .inl hx
      · exact .inr ⟨k,v,(hj k).mpr (.inl hk),hv,hx⟩
      · exact .inr ⟨i,a,(hj i).mpr (.inr rfl),ha,hx⟩
    · rintro (hx | ⟨k,v,hk,hv,hx⟩)
      · exact .inl (.inl hx)
      rcases (hj k).mp hk with hk | e
      · exact .inl (.inr ⟨k,v,hk,hv,hx⟩)
      · subst k
        exact .inr (hf.2.2 _ _ _ hv ha ▸ hx)

theorem closed_stages (Z : ZF M) (hw : Omega w) (hc : CantorSpace c w)
    (hf : Graph f w) (hu : SeqUnion l f w)
    (h : ∀ k v, Get f k v → Closed v c w ∧ Sub v A)
    (hb : Closed b c w) (hba : Sub b A) (hj : JoinSet u l b) :
    ∃ g, Graph g w ∧ Increasing g ∧ SeqUnion u g w ∧
      ∀ n t, Get g n t → Stage t b f n ∧ Closed t c w ∧ Sub t A := by
  obtain ⟨s,hs⟩ := Z.power c
  obtain ⟨g,hg,he⟩ := Z.makeMap w s (fun e => Stage (e sndV) (e (par b)) (e (par f))
      (e fstV) ∧ Closed (e sndV) (e (par c)) (e (par w)))
    (by apply D.conj; apply stageD; apply closedD) (by
      intro n hn
      obtain ⟨t,ht,ht'⟩ := stage_closed Z hw hc hf (fun i a ha => (h i a ha).1) hb hn
      refine ⟨t,⟨(hs t).mpr ht.1,ht',ht⟩,?_⟩
      rintro v ⟨_,hv,_⟩
      exact Z.ext fun x => (hv x).trans (ht' x).symm)
  change ∀ n t, Get g n t → Stage t b f n ∧ Closed t c w at he
  refine ⟨g,hg.1,?_,?_,fun n t hnt => ⟨(he n t hnt).1,(he n t hnt).2,?_⟩⟩
  · intro i j v t hij hv ht x hx
    apply ((he j t ht).1 x).mpr
    rcases ((he i v hv).1 x).mp hx with hx | ⟨k,a,hk,ha,hx⟩
    · exact .inl hx
    · exact .inr ⟨k,a,hw.transitive Z (hg.1.domain ht) i hij k hk,ha,hx⟩
  · intro x
    rw [hj x,hu x]
    constructor
    · rintro (⟨i,v,hi,hv,hx⟩ | hx)
      · obtain ⟨j,hj⟩ := Z.succ i
        have hjw := hw.1.2 _ _ hi hj
        obtain ⟨t,ht⟩ := hg.total hjw
        exact ⟨j,t,hjw,ht,((he j t ht).1 x).mpr
          (.inr ⟨i,v,(hj i).mpr (.inr rfl),hv,hx⟩)⟩
      · obtain ⟨z,_,hzw⟩ := hw.1.1
        obtain ⟨v,hv⟩ := hg.total hzw
        exact ⟨z,v,hzw,hv,((he z v hv).1 x).mpr (.inl hx)⟩
    · rintro ⟨n,t,_,ht,hx⟩
      rcases ((he n t ht).1 x).mp hx with hx | ⟨i,v,_,hv,hx⟩
      · exact .inr hx
      · exact .inl ⟨i,v,hf.domain hv,hv,hx⟩
  · intro x hx
    rcases ((he n t hnt).1 x).mp hx with hx | ⟨k,a,_,ha,hx⟩
    · exact hba x hx
    · exact (h k a ha).2 x hx

#check Closed.join
#check stage_closed
#check closed_stages
#print axioms Closed.join
#print axioms stageD
#print axioms stage_closed
#print axioms closed_stages
end DMeasure
end IU.SmallTests
