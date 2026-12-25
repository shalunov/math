import Mathlib.Order.CompleteBooleanAlgebra
import Mathlib.Data.Set.Countable

universe u

namespace InvariantsUniversality.HomogeneousHost
open Set Function
open scoped Classical
noncomputable section
set_option maxHeartbeats 750000

variable {B : Type u} [CompleteBooleanAlgebra B]

/-- A proper Boolean filter read. No ambient model-generic ultrafilter
is stipulated; the existence theorem meets only a specified
countable list of (possibly uncountable) Boolean covers. -/
structure BooleanRead (B : Type u) [CompleteBooleanAlgebra B] where
  yes : Set B
  one : ⊤∈yes
  zero : ⊥∉yes
  up : ∀ {a b},a∈yes → a≤b → b∈yes
  meet : ∀ {a b},a∈yes → b∈yes → a⊓b∈yes

theorem BooleanRead.not_compl {R : BooleanRead B} {b : B} (h : b∈R.yes) :
    bᶜ∉R.yes := by
  intro g
  exact R.zero (inf_compl_eq_bot' (x:=b) ▸ R.meet h g)

private theorem booleanCover_below {A : Set B} (H : sSup A=⊤) {b : B} (hb : b≠⊥) :
    ∃ a∈A,b⊓a≠⊥ := by
  by_contra! h
  have e : b⊓sSup A=⊥ := by
    rw [inf_sSup_eq]
    exact iSup_eq_bot.mpr fun a=>iSup_eq_bot.mpr (h a)
  apply hb
  simpa only [H,inf_top_eq] using e

private def booleanReadConditions (U : ℕ→Set B) (hU : ∀ n,sSup (U n)=⊤)
    (b : B) (hb : b≠⊥) : ℕ→{p : B // p≠⊥}
  | 0 => ⟨b,hb⟩
  | n+1 =>
    let p := booleanReadConditions U hU b hb n
    let c := booleanCover_below (hU n) p.2
    ⟨p.val⊓c.choose,c.choose_spec.2⟩

theorem exists_booleanRead_meeting [Nontrivial B] (U : ℕ→Set B) (hU : ∀ n,sSup (U n)=⊤)
    (b : B) (hb : b≠⊥) :
    ∃ R : BooleanRead B,b∈R.yes ∧ ∀ n,∃ q∈U n,q∈R.yes := by
  let p := booleanReadConditions U hU b hb
  have anti : Antitone (fun n=>(p n).val) := antitone_nat_of_succ_le fun n=>inf_le_left
  let A : Set B := {q | ∃ n,(p n).val≤q}
  let R : BooleanRead B :=
    { yes := A
      one := ⟨0,le_top⟩
      zero := by rintro ⟨n,hn⟩; exact (p n).2 (bot_unique hn)
      up := fun ⟨n,hn⟩ h=>⟨n,hn.trans h⟩
      meet := fun ⟨m,hm⟩ ⟨n,hn⟩=>⟨max m n,
        le_inf ((anti (le_max_left _ _)).trans hm) ((anti (le_max_right _ _)).trans hn)⟩ }
  refine ⟨R,⟨0,le_rfl⟩,?_⟩
  intro n
  let c := booleanCover_below (hU n) (p n).2
  exact ⟨c.choose,c.choose_spec.1,n+1,inf_le_right⟩

theorem BooleanRead.decision_of_partition {R : BooleanRead B} {q : B}
    (h : ∃ w∈({q,qᶜ} : Set B),w∈R.yes) :
    qᶜ∈R.yes↔q∉R.yes := by
  constructor
  · exact fun hc hq=>R.not_compl hq hc
  · intro hq
    obtain ⟨w,hw,hy⟩:=h
    rcases (mem_insert_iff.mp hw) with e|e
    · exact (hq (e ▸ hy)).elim
    · exact (mem_singleton_iff.mp e) ▸ hy

def BooleanRead.hits (R : BooleanRead B) (S : Set B) : Prop :=
  ∃ q∈S,q∈R.yes

def BooleanRead.respects (R : BooleanRead B) (C : Set (Set B)) : Prop :=
  ∀ S∈C,R.hits S

end
end InvariantsUniversality.HomogeneousHost
