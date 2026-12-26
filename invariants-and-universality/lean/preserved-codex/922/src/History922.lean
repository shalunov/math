import Bank922

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

open Brief922 InvariantsUniversality InvariantsUniversality.HKLColoring
open InvariantsUniversality.Effective.KW922Eval
open InvariantsUniversality.Effective.KW922G17 InvariantsUniversality.Effective.KW922G29
open MeasureTheory Nat

namespace IU922

namespace Numerical

open JPCube.Effective (Ar Fn RealVar)
open Computable
namespace Stage

variable {R : Ranking req} (D : Ranking (solves R))

theorem next_solution {i : ℕ} (hi : req i) {L : ℕ → Q} (h : prior D i L) :
    ∃ a, solves R a ∧ task a = i ∧ ∀ j, R.before j i → prev a j = L j := by
  have hh := prior_hyp D hi h
  have m : ∀ j, admitted D (L j) := by
    intro j
    by_cases f : R.before j i
    · obtain ⟨a,v,_,e⟩ := h.1 _ f
      exact .inr ⟨a,v,e⟩
    exact .inl (h.2 j f)
  obtain ⟨hc,hl⟩ := ordered D m
  obtain ⟨r,y,g,a,u,_⟩ := requested_stage hc hl hh hi
  obtain ⟨d,hd,e⟩ := bank_name hh
  obtain ⟨k,hk,p⟩ := mask_name a.2.1
  obtain ⟨b,hb⟩ := (point_iff y).mp a.2.2.2.1
  refine ⟨tuple i d k b,?_⟩
  simp only [solves,base,task,prev,current,memo,key,pt,tuple,left,right,unpair_pair,
    e,p,hb.value]
  exact ⟨⟨⟨hi,hd,hk,⟨_,hb⟩⟩,a.1,fun j _ => g j,u⟩,trivial,fun _ _ => trivial⟩

theorem record_exists {i : ℕ} (hi : req i) : ∃ a, record D a ∧ task a = i := by
  classical
  induction R.acc hi with
  | intro i _ ih =>
    have f (j) : ∃ q, (R.before j i → ∃ b, record D b ∧ task b = j ∧ q = current b) ∧
        (¬ R.before j i → q = blank) := by
      by_cases g : R.before j i
      · obtain ⟨b,hb,eb⟩ := ih j g (R.prior hi g)
        exact ⟨current b,fun _ => ⟨b,hb,eb,rfl⟩,fun z => (z g).elim⟩
      exact ⟨blank,fun z => (g z).elim,fun _ => rfl⟩
    choose L h using f
    have hp : prior D i L := ⟨fun j => (h j).1,fun j => (h j).2⟩
    obtain ⟨a,ha,ea,v⟩ := pick_exists D (next_solution D hi hp)
    refine ⟨a,⟨ha,?_⟩,ea⟩
    rw [ea]
    intro j hj
    obtain ⟨b,hb,eb,w⟩ := hp.1 j hj
    refine ⟨b,⟨ha,hb.1⟩,eb,?_,(v _ hj).trans w⟩
    intro k hk
    have hk' := R.trans hk hj
    obtain ⟨c,hc,ec,u⟩ := hp.1 k hk'
    rw [v _ hk',u,← ec]
    exact (recorded D hb hc (by rw [ec,eb]; exact hk)).symm

theorem record_graph {a : ℕ} (h : record D a) :
    GraphCode (packIndex (key a)) (tags (current a)) :=
  pack_decodes (masked_decode h.1.1.1.2.2.1)

def roster : Set ℕ := {n | ∃ a, record D a ∧ packIndex (key a) = n}

theorem roster_code : Indexed (roster D) := by
  apply high_index.mp
  apply High.ex
  exact ((high_record D).sub snd).and (High.atom (Primrec.eq.comp
    (packIndex_pr.comp (pl.comp (pr.comp (pr.comp Primrec.snd)))) Primrec.fst).computablePred)

theorem roster_family :
    ∃ L : ℕ → Q, (∀ n ∈ roster D, GraphCode n (tags (L n))) ∧ Chain L ∧
      (∀ j, Condition (L j)) ∧ ∀ i ∈ requirement, ∃ n ∈ roster D, ∃ y,
        TypicalConstantSelection.Hyperarithmetic y ∧ onCube (left i) (L n) y := by
  have f (n) : ∃ q, admitted D q ∧ (n ∈ roster D → GraphCode n (tags q)) := by
    by_cases h : n ∈ roster D
    · obtain ⟨a,ha,rfl⟩ := h
      exact ⟨current a,.inr ⟨a,ha,rfl⟩,fun _ => record_graph D ha⟩
    exact ⟨blank,.inl rfl,fun z => (h z).elim⟩
  choose L h using f
  obtain ⟨hc,hl⟩ := ordered D (L := L) (fun n => (h n).1)
  refine ⟨L,fun n => (h n).2,hc,hl,?_⟩
  intro i hi
  obtain ⟨a,ha,rfl⟩ := record_exists D hi
  let n := packIndex (key a)
  have hn : n ∈ roster D := ⟨a,ha,rfl⟩
  have e := (split_decodes ((h n).2 hn)).unique (split_decodes (record_graph D ha))
  refine ⟨n,hn,read (pt a),(point_iff _).mpr ⟨_,named ha.1.1.1.2.2.2⟩,?_⟩
  rw [e]
  exact ha.1.1.2.2.2

end Stage
end Numerical
end IU922
