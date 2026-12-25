import IUGregoryActualCanonicalFiniteRosterExtensions
import IUGregoryActualCanonicalOrderedThreeColumnRead
import Mathlib.Data.Set.Countable

namespace InvariantsUniversality.GregoryFragment
open Set Function Filter Topology MeasureTheory
open InvariantsUniversality.GregoryCollapse
open scoped Classical Topology

/-- A genuine injective array realizes the three specified supplies
and all countably many actual open tests. One exact stage includes
the next requested real, enters the next open tail section, and
readPrefix to the next occupied position. -/
theorem actual_fair_threeColumn_array
    (A : ℕ → Set Cantor) (cA : ∀ c<3,(A c).Countable)
    (fresh : ActualFreshColumnSupplies A)
    (apart : ∀ i j,i<3→j<3→i≠j→Disjoint (A i) (A j))
    (U : ℕ → Set ValueList) (good : ActualArrayHasGoodSections U A) :
    ∃ z : ValueList,Injective z ∧ (∀ c<3,range (actualColumn c z) = A c) ∧ ∀ j,z∈U j := by
  let Req := Σ c : Fin 3,A c.val
  let (c : Fin 3) : Countable (A c.val) := (cA c.val c.isLt).to_subtype
  let : Countable Req := inferInstance
  have any : (A 0).Nonempty := by
    obtain ⟨x,_,hx,_⟩ := fresh 0 (by decide) univ isOpen_univ Set.univ_nonempty ∅ finite_empty
    exact ⟨x,hx⟩
  let : Nonempty Req := ⟨⟨0,⟨any.choose,any.choose_spec⟩⟩⟩
  obtain ⟨ask,surj⟩ := exists_surjective_nat Req
  have hex (p : ActualFairPrefix A) (n : ℕ) :
      ∃ q : ActualFairPrefix A,q.row≤p.row ∧ n+1≤q.row.width ∧
        q.Has (ask n).1.val (ask n).2.val ∧
        ∀ z,actualPrefixRead q.row z → z∈U n := by
    obtain ⟨a,ha,inc⟩ := ActualFairPrefix.extend_has fresh apart p
      (ask n).1.val (ask n).1.isLt (ask n).2.val (ask n).2.property
    obtain ⟨b,hb,meet⟩ := ActualFairPrefix.extend_into_open_test fresh U good a n
    obtain ⟨q,hq,cap⟩ := ActualFairPrefix.extend_to_at_least fresh b (n+1)
    exact ⟨q,hq.trans (hb.trans ha),cap,
      ActualFairPrefix.has_of_extension (hq.trans hb) inc,
      fun z hz => meet z (ActualFairPrefix.prefixRead_of_extension hq hz)⟩
  choose next hN using hex
  let stage : ℕ→ActualFairPrefix A :=
    Nat.rec ActualFairPrefix.empty (fun n p => next p n)
  have nextSpec (n : ℕ) : (stage (n+1)).row ≤ (stage n).row ∧
      n+1≤(stage (n+1)).row.width ∧
      (stage (n+1)).Has (ask n).1.val (ask n).2.val ∧
      ∀ z,actualPrefixRead (stage (n+1)).row z → z∈U n :=
    hN (stage n) n
  have width (n : ℕ) : n ≤ (stage n).row.width := by
    cases n with
    | zero => exact Nat.zero_le _
    | succ n => exact (nextSpec n).2.1
  have anti : Antitone (fun n => (stage n).row) :=
    antitone_nat_of_succ_le fun n => (nextSpec n).1
  let pos (i : ℕ) : Fin (stage (i+1)).row.width :=
    ⟨i,(Nat.lt_succ_self i).trans_le (width (i+1))⟩
  let z (i : ℕ) := (stage (i+1)).row.read (pos i)
  have readPrefix (n : ℕ) : actualPrefixRead (stage n).row z := by
    intro i
    by_cases le : n ≤ i.val+1
    · obtain ⟨_,e⟩ := CollapseCondition.old_slot (anti le) i.val i.isLt
      exact e
    · have ge : i.val+1 ≤ n := by omega
      obtain ⟨_,e⟩ := CollapseCondition.old_slot (anti ge) i.val (pos i.val).isLt
      exact e.symm
  refine ⟨z,?_,?_,fun n => (nextSpec n).2.2.2 z (readPrefix (n+1))⟩
  · intro i j e
    let n := max (i+1) (j+1)
    let u : Fin (stage n).row.width :=
      ⟨i,(Nat.lt_succ_self i).trans_le ((le_max_left _ _).trans (width n))⟩
    let v : Fin (stage n).row.width :=
      ⟨j,(Nat.lt_succ_self j).trans_le ((le_max_right _ _).trans (width n))⟩
    have h := (readPrefix n u).symm.trans (e.trans (readPrefix n v))
    exact congrArg Fin.val ((stage n).row.faithful h)
  · intro c hc
    ext a
    constructor
    · rintro ⟨i,rfl⟩
      let k := 3*i+c
      have value := (stage (k+1)).valid (pos k)
      have e : (pos k).val%3=c := by
        change (3*i+c)%3=c
        omega
      rw [e] at value
      exact value
    · intro ha
      let req : Req := ⟨⟨c,hc⟩,⟨a,ha⟩⟩
      obtain ⟨n,hn⟩ := surj req
      have present := (nextSpec n).2.2.1
      rw [hn] at present
      obtain ⟨i,mod,read⟩ := present
      have sx : 3*(i.val/3)+c=i.val := by
        change i.val%3=c at mod
        omega
      refine ⟨i.val/3,?_⟩
      change z (3*(i.val/3)+c)=a
      rw [sx]
      exact (readPrefix (n+1) i).trans read

end InvariantsUniversality.GregoryFragment

#print axioms InvariantsUniversality.GregoryFragment.actual_fair_threeColumn_array
