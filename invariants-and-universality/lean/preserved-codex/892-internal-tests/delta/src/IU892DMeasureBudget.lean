import IU892MCategory
import IU892DMeasureHull
import IU892DMeasureOpen

/-! Small differences for increasing exhaustions. Work throughout in
the model, including when the requested budget has a nonstandard
denominator. A single rational mesh detects a gap above that budget. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1000000

open FirstOrder Language
namespace IU.SmallTests
universe u
variable {M : Type u} [L.Structure M]

namespace DMeasure
variable {w mu c a b d e f r q : M}

theorem boundary (Z : ZF M) (hw : Omega w) (hr : UnitCut r w)
    (hq : q ∈ₘ w) (hp : Positive q) :
    ∃ i j, i ∈ₘ w ∧ Succ j i ∧ (EmptySet i ∨ Get r i q) ∧ ¬ Get r j q := by
  by_contra hn
  have h : EmptySet q ∨ Get r q q := by
    refine hw.induct Z (fun e => EmptySet (e arg) ∨ Get (e (param r)) (e arg) (e (param q)))
      (by apply D.disj; apply D.EmptySet; apply D.Get) ?_ ?_ q hq
    · exact fun _ hz => .inl hz
    · exact fun i j hi hj ih => .inr
        (Classical.byContradiction fun he => hn ⟨i,j,hi,hj,ih,he⟩)
  obtain ⟨x,hx⟩ := hp
  exact h.elim (fun hz => hz x hx) (fun h' => Z.irrefl _ (hr.record h').2)

/-- One rational test on a Borel subset suffices to force the error
of that subset below the chosen budget. -/
theorem test_for_budget (Z : ZF M) (hw : Omega w) (hm : Probability mu c w)
    (ha : BorelSet a c w) (hd : d ∈ₘ w) :
    ∃ i q, RatCode i q w ∧ (EmptySet i ∨ PositiveAt mu a i q) ∧
      ∀ b e, BorelSet b c w → Sub b a → DiffSet e a b →
        (EmptySet i ∨ PositiveAt mu b i q) → Budget mu e d := by
  obtain ⟨s,hs,hmap,hcut,_,_,hadd,_⟩ := hm
  obtain ⟨r,hr⟩ := hmap.2.1 _ ((hs a).mpr ha)
  obtain ⟨z,hz,hzw⟩ := hw.1.1
  obtain ⟨o,ho⟩ := Z.succ z
  obtain ⟨t,ht⟩ := Z.succ o
  have htw := hw.1.2 _ _ (hw.1.2 _ _ hzw ho) ht
  have hpo : Positive o := ⟨z,(ho z).mpr (.inr rfl)⟩
  obtain ⟨q,hq,hpq,hlt⟩ := rat_two_below Z hw (t := t) ⟨z,o,hz,ho,ht⟩ hd hpo
  obtain ⟨i,j,hi,hj,hip,hjn⟩ := boundary Z hw (hcut _ _ hr) hq hpq
  refine ⟨i,q,⟨hi,hq,hpq⟩,hip.imp_right (fun h => ⟨r,hr,h⟩),?_⟩
  rintro b e hb hba he hib u hu ⟨n,hn,hud⟩
  have hu' := hu.single hz Z
  have ho' := One.single (o := o) ⟨z,hz,ho⟩ hz Z
  have eu : u = o := Z.ext fun x => (hu' x).trans (ho' x).symm
  subst u
  have htq := (hcut e n hn).2.1 t q o d ⟨htw,hq,hpq⟩ hud hlt
  obtain ⟨m,hm⟩ := hmap.2.1 _ ((hs b).mpr hb)
  have him : EmptySet i ∨ Get m i q := by
    rcases hib with h | ⟨m',hm',h⟩
    · exact .inl h
    · exact .inr (hmap.2.2 _ _ _ hm' hm ▸ h)
  obtain ⟨hdis,hjoin⟩ := he.pieces hba
  obtain ⟨k,hk⟩ := Z.succ j
  have hjw := hw.1.2 _ _ hi hj
  have hsum := ((Z.sumZero i hz).stepRight Z ho hj).stepRight Z ht hk
  exact hjn ((hadd _ _ _ _ _ _ hm hn hdis hjoin hr j q ⟨hjw,hq,hpq⟩).mpr
    ⟨q,i,t,k,⟨hi,hq,hpq⟩,htw,hw.1.2 _ _ hjw hk,him,.inr htq,hsum,rat_less_step Z hk hpq⟩)

/-- Continuity from below in terms of the actual Borel difference. -/
theorem exhaustion_budget (Z : ZF M) (hw : Omega w) (hm : Probability mu c w)
    (hf : Graph f w) (hb : ∀ i b, Get f i b → BorelSet b c w)
    (hinc : Increasing f) (ha : SeqUnion a f w) (hd : d ∈ₘ w) :
    ∃ n b e, Get f n b ∧ Sub b a ∧ DiffSet e a b ∧ BorelSet e c w ∧ Budget mu e d := by
  have ha' := BorelSet.seq ha hf hb
  obtain ⟨i,q,hi,hpos,htest⟩ := test_for_budget Z hw hm ha' hd
  have found : ∃ n b, Get f n b ∧ (EmptySet i ∨ PositiveAt mu b i q) := by
    rcases hpos with hz | hp
    · obtain ⟨n,_,hn⟩ := hw.1.1
      obtain ⟨b,hb'⟩ := hf.2.1 n hn
      exact ⟨n,b,hb',.inl hz⟩
    · obtain ⟨s,hs,_,_,_,_,_,h⟩ := hm
      have hmap : MapTo f w s := ⟨hf,fun n b h => (hs b).mpr (hb n b h)⟩
      obtain ⟨n,b,hnb,hp'⟩ := (h f a i q hmap hinc ha hi).mp hp
      exact ⟨n,b,hnb,.inr hp'⟩
  obtain ⟨n,b,hnb,hpos⟩ := found
  have hba : Sub b a := fun x hx => (ha x).mpr ⟨n,b,hf.domain hnb,hnb,hx⟩
  obtain ⟨e,he⟩ := Z.diff a b
  have hbor := hb n b hnb
  exact ⟨n,b,e,hnb,hba,he,ha'.relative_diff Z hbor he,htest b e hbor hba he hpos⟩

theorem open_inner_budget (Z : ZF M) (hw : Omega w) (hc : CantorSpace c w)
    (hm : Probability mu c w) (ha : OpenIn a c w) (hd : d ∈ₘ w) :
    ∃ n b e, n ∈ₘ w ∧ Core b a c n ∧ Sub b a ∧ Clopen b c w ∧ BorelSet b c w ∧
      DiffSet e a b ∧ BorelSet e c w ∧ Budget mu e d := by
  obtain ⟨f,hf,hi,hu,h⟩ := open_exhaustion Z hw hc ha
  obtain ⟨n,b,e,hnb,hba,he,hbe,hbud⟩ := exhaustion_budget Z hw hm hf
    (fun _ _ k => (h _ _ k).2.1) hi hu hd
  obtain ⟨hcore,hbor,hcl⟩ := h n b hnb
  exact ⟨n,b,e,hf.domain hnb,hcore,hba,hcl,hbor,he,hbe,hbud⟩

theorem closed_outer_budget (Z : ZF M) (hw : Omega w) (hc : CantorSpace c w)
    (hm : Probability mu c w) (ha : Closed a c w) (hd : d ∈ₘ w) :
    ∃ b e, Sub a b ∧ Clopen b c w ∧ BorelSet b c w ∧
      DiffSet e b a ∧ BorelSet e c w ∧ Budget mu e d := by
  obtain ⟨ha,v,hv,hop⟩ := ha
  obtain ⟨_,u,e,_,_,huv,⟨hu,b,hb,hob⟩,hbu,he,hbe,hbud⟩ :=
    open_inner_budget Z hw hc hm hop hd
  have he' : DiffSet e b a := by
    intro x
    rw [he x,hv x,hb x]
    exact ⟨fun h => ⟨⟨h.1.1,h.2⟩,h.1.2⟩,fun h => ⟨⟨h.1.1,h.2⟩,h.1.2⟩⟩
  have hu' : DiffSet u c b := by
    intro x
    rw [hb x]
    exact ⟨fun h => ⟨hu.1 x h,fun k => k.2 h⟩,
      fun k => Classical.byContradiction fun h => k.2 ⟨k.1,h⟩⟩
  exact ⟨b,e,fun x h => (hb x).mpr ⟨ha x h,fun hx => ((hv x).mp (huv x hx)).2 h⟩,
    ⟨hob,u,hu',hu⟩,hbu.diff hb,he',hbe,hbud⟩

#check test_for_budget
#check exhaustion_budget
#check open_inner_budget
#check closed_outer_budget
#print axioms boundary
#print axioms test_for_budget
#print axioms exhaustion_budget
#print axioms open_inner_budget
#print axioms closed_outer_budget
end DMeasure
end IU.SmallTests
