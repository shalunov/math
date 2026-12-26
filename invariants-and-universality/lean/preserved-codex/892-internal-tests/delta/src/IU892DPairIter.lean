import IU892MCategory

/-! Iteration along the model's own omega. Separation gives the least
relation containing the initial pair and closed under one more step.
Inversion and internal induction make it a total graph. -/

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1000000

open FirstOrder Language
namespace IU.SmallTests.Pairing
universe u v
variable {M : Type u} [L.Structure M] {α : Type v}
variable {w d x z f i j a b : M}

theorem succ_eq (Z : ZF M) (ha : Succ a i) (hb : Succ b i) : a = b :=
  Z.ext fun k => (ha k).trans (hb k).symm

theorem pred_eq (Z : ZF M) (ha : Succ i a) (hb : Succ i b) : a = b := by
  rcases (hb a).mp ((ha a).mpr (.inr rfl)) with hab | e
  · rcases (ha b).mp ((hb b).mpr (.inr rfl)) with hba | e
    · obtain ⟨p,hp⟩ := Z.pair a b
      have h1 := (hp a).mpr (.inl rfl)
      have h2 := (hp b).mpr (.inr rfl)
      obtain ⟨t,ht,hmin⟩ := Z.foundation p ⟨a,h1⟩
      rcases (hp t).mp ht with rfl | rfl
      · exact (hmin _ hba h2).elim
      · exact (hmin _ hab h1).elim
    · exact e.symm
  · exact e

theorem cases_nat (Z : ZF M) (hw : Omega w) (hz : EmptySet z) (hi : i ∈ₘ w) :
    i = z ∨ ∃ j, j ∈ₘ w ∧ Succ i j := by
  refine hw.induct Z (fun e => e arg = e (param z) ∨ ∃ l, l ∈ₘ e (param w) ∧ Succ (e arg) l)
    ?_ (fun _ h => .inl (Z.uniqEmpty h hz)) (fun k _ hk hs _ => .inr ⟨k,hk,hs⟩) i hi
  apply D.disj; apply D.eq; apply D.ex; apply D.conj; apply D.atom; apply D.Succ

def ClosedIter (r f z x : M) : Prop :=
  Get r z x ∧ ∀ i j a b, Get r i a → Succ j i → Get f a b → Get r j b

theorem closedD (r f z x : α) :
    D fun v : α → M => ClosedIter (v r) (v f) (v z) (v x) := by
  unfold ClosedIter
  apply D.conj; apply D.Get
  apply D.all; apply D.all; apply D.all; apply D.all
  apply D.imp; apply D.Get; apply D.imp; apply D.Succ; apply D.imp; apply D.Get; apply D.Get

theorem iterate (Z : ZF M) (hw : Omega w) (hz : EmptySet z) (hzw : z ∈ₘ w)
    (hx : x ∈ₘ d) (hf : MapTo f d d) :
    ∃ r, MapTo r w d ∧ ClosedIter r f z x := by
  obtain ⟨p,hp⟩ := Z.product w d
  obtain ⟨r,hr,h⟩ := Z.relation hp
    (fun e => ∀ s, ClosedIter s (e (par f)) (e (par z)) (e (par x)) → Get s (e fstV) (e sndV))
    (by apply D.all; apply D.imp; apply closedD; apply D.Get)
  change ∀ i a, Get r i a ↔ i ∈ₘ w ∧ a ∈ₘ d ∧ ∀ s, ClosedIter s f z x → Get s i a at h
  have hc : ClosedIter r f z x := by
    refine ⟨(h z x).mpr ⟨hzw,hx,fun _ hs => hs.1⟩,?_⟩
    intro i j a b hi hj hab
    obtain ⟨hiw,_,ht⟩ := (h i a).mp hi
    exact (h j b).mpr ⟨hw.1.2 i j hiw hj,hf.range hab,
      fun s hs => hs.2 i j a b (ht s hs) hj hab⟩
  obtain ⟨s,_,hs⟩ := Z.relation hp (fun e =>
    (e fstV = e (par z) ∧ e sndV = e (par x)) ∨
    ∃ i a, Get (e (par r)) i a ∧ Succ (e fstV) i ∧ Get (e (par f)) a (e sndV))
    (by
      apply D.disj; apply D.conj; apply D.eq; apply D.eq
      apply D.ex; apply D.ex; apply D.conj; apply D.Get; apply D.conj; apply D.Succ; apply D.Get)
  change ∀ j b, Get s j b ↔ j ∈ₘ w ∧ b ∈ₘ d ∧
    ((j = z ∧ b = x) ∨ ∃ i a, Get r i a ∧ Succ j i ∧ Get f a b) at hs
  have hs' : ClosedIter s f z x := by
    refine ⟨(hs z x).mpr ⟨hzw,hx,.inl ⟨rfl,rfl⟩⟩,?_⟩
    intro i j a b hi hj hab
    obtain ⟨hiw,_,ha⟩ := (hs i a).mp hi
    refine (hs j b).mpr ⟨hw.1.2 i j hiw hj,hf.range hab,.inr ⟨i,a,?_,hj,hab⟩⟩
    rcases ha with ⟨rfl,rfl⟩ | ⟨l,t,hl,hi',ht⟩
    · exact hc.1
    · exact hc.2 l i t a hl hi' ht
  have inv (i a : M) (hi : Get r i a) := ((hs i a).mp (((h i a).mp hi).2.2 s hs')).2.2
  have unique : ∀ i, i ∈ₘ w → ∃ a, Get r i a ∧ ∀ b, Get r i b → b = a := by
    refine hw.induct Z (fun e => ∃ a, Get (e (param r)) (e arg) a ∧
      ∀ b, Get (e (param r)) (e arg) b → b = a) ?_ ?_ ?_
    · apply D.ex; apply D.conj; apply D.Get; apply D.all; apply D.imp; apply D.Get; apply D.eq
    · intro k hk
      have he := Z.uniqEmpty hk hz
      subst k
      refine ⟨x,hc.1,fun b hb => ?_⟩
      rcases inv z b hb with h₀ | ⟨i,_,_,hsi,_⟩
      · exact h₀.2
      · exact (hz i ((hsi _).mpr (.inr rfl))).elim
    · rintro i j _ hj ⟨a,ha,ua⟩
      obtain ⟨b,hb⟩ := hf.total ((h i a).mp ha).2.1
      refine ⟨b,hc.2 i j a b ha hj hb,fun t ht => ?_⟩
      rcases inv j t ht with ⟨e,_⟩ | ⟨l,c,hl,hjl,ht'⟩
      · subst j
        exact (hz i ((hj _).mpr (.inr rfl))).elim
      · have e := pred_eq Z hjl hj
        subst l
        have e' : c = a := ua c hl
        subst c
        exact hf.single ht' hb
  refine ⟨r,⟨⟨?_,?_,?_⟩,fun i a hi => ((h i a).mp hi).2.1⟩,hc⟩
  · intro t ht
    obtain ⟨i,a,hi,_,hop⟩ := (hp t).mp (hr t ht)
    exact ⟨i,a,hi,hop⟩
  · intro i hi
    obtain ⟨a,ha,_⟩ := unique i hi
    exact ⟨a,ha⟩
  · intro i a b ha hb
    obtain ⟨_,_,hu⟩ := unique i ((h i a).mp ha).1
    exact (hu a ha).trans (hu b hb).symm

#check iterate
#print axioms succ_eq
#print axioms pred_eq
#print axioms cases_nat
#print axioms closedD
#print axioms iterate
end IU.SmallTests.Pairing
