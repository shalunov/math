import IUGregoryActualBooleanTreeRankLoss
import IUGregoryActualNamedClosedWitnessCore
import Mathlib.Order.Disjointed
import Mathlib.Data.List.OfFn

namespace InvariantsUniversality.GregoryFragment.BooleanTreeRank
open Set Function Order Ordinal
open InvariantsUniversality.GregoryCollapse
open scoped Classical
universe u

variable {B : Type u} [CompleteBooleanAlgebra B]

/-- The same mass is propagated along a genuine word. Split each
parent by the least possible surviving child in the complete algebra. -/
noncomputable def wordMass (live : List ℕ→B) (p : B) :
    (n : ℕ) → (Fin n→ℕ) → B
  | 0,_ => p
  | n+1,t => wordMass live p n (Fin.init t) ⊓
      disjointed (fun i : ℕ => treeSurvivor live (List.ofFn (Fin.init t)++[i])) (t (Fin.last n))

theorem wordMass_snoc (live : List ℕ→B) (p : B) {n : ℕ} (t : Fin n→ℕ) (i : ℕ) :
    wordMass live p (n+1) (Fin.snoc t i) = wordMass live p n t ⊓
      disjointed (fun j : ℕ=>treeSurvivor live (List.ofFn t++[j])) i := by
  simp only [wordMass,Fin.init_snoc,Fin.snoc_last]

theorem ofFn_snoc_nat {n : ℕ} (t : Fin n→ℕ) (i : ℕ) :
    List.ofFn (Fin.snoc t i) = List.ofFn t++[i] := by
  rw [List.ofFn_succ']
  simp only [Fin.snoc_castSucc,Fin.snoc_last,List.concat_eq_append]

theorem wordMass_le_survivor (live : List ℕ→B) (p : B) (hp : p≤treeSurvivor live [])
    (n : ℕ) (t : Fin n→ℕ) :
    wordMass live p n t ≤ treeSurvivor live (List.ofFn t) := by
  cases n with
  | zero => simpa only [wordMass,List.ofFn_zero] using hp
  | succ n =>
    have e := Fin.snoc_init_self t
    rw [← e,wordMass_snoc,ofFn_snoc_nat]
    exact inf_le_right.trans (disjointed_le _ _)

theorem wordMass_le_init (live : List ℕ→B) (p : B) (n : ℕ) (t : Fin (n+1)→ℕ) :
    wordMass live p (n+1) t ≤ wordMass live p n (Fin.init t) :=
  inf_le_left

theorem wordMass_children (live : List ℕ→B) (p : B) (hp : p≤treeSurvivor live [])
    (n : ℕ) (t : Fin n→ℕ) :
    (⨆ i : ℕ,wordMass live p (n+1) (Fin.snoc t i)) = wordMass live p n t := by
  simp only [wordMass_snoc,← inf_iSup_eq,iSup_disjointed]
  apply inf_eq_left.mpr
  exact (wordMass_le_survivor live p hp n t).trans
    ((treeSurvivor_eq live (List.ofFn t)).le.trans inf_le_right)

theorem wordMass_total (live : List ℕ→B) (p : B) (hp : p≤treeSurvivor live [])
    (n : ℕ) : (⨆ t : Fin n→ℕ,wordMass live p n t)=p := by
  induction n with
  | zero => simp [wordMass]
  | succ n ih =>
    let e := Fin.snocEquiv (n:=n) (fun _ => ℕ)
    rw [← e.iSup_comp,iSup_prod,iSup_comm]
    change (⨆ (t : Fin n→ℕ) (i : ℕ),wordMass live p (n+1) (Fin.snoc t i))=p
    simp only [wordMass_children live p hp]
    exact ih

theorem wordMass_le_start (live : List ℕ→B) (p : B) (n : ℕ) (t : Fin n→ℕ) :
    wordMass live p n t ≤ p := by
  induction n with
  | zero => rfl
  | succ n ih => exact (wordMass_le_init live p n t).trans (ih (Fin.init t))

theorem wordMass_disjoint (live : List ℕ→B) (p : B) (n : ℕ)
    (t s : Fin n→ℕ) (ne : t≠s) :
    Disjoint (wordMass live p n t) (wordMass live p n s) := by
  induction n with
  | zero => exact (ne (funext fun i => Fin.elim0 i)).elim
  | succ n ih =>
    by_cases he : Fin.init t = Fin.init s
    · have last : t (Fin.last n) ≠ s (Fin.last n) := by
        intro e
        exact ne ((Fin.snoc_init_self t).symm.trans (by
          rw [he,e,Fin.snoc_init_self]))
      change Disjoint
        (wordMass live p n (Fin.init t) ⊓ disjointed
          (fun i : ℕ=>treeSurvivor live (List.ofFn (Fin.init t)++[i])) (t (Fin.last n)))
        (wordMass live p n (Fin.init s) ⊓ disjointed
          (fun i : ℕ=>treeSurvivor live (List.ofFn (Fin.init s)++[i])) (s (Fin.last n)))
      rw [he]
      exact (disjoint_disjointed _ last).mono inf_le_right inf_le_right
    · exact (ih (Fin.init t) (Fin.init s) he).mono
        (wordMass_le_init live p n t) (wordMass_le_init live p n s)

noncomputable def wordPartialDigit (live : List ℕ→B) (p : B) (n k : ℕ) : B :=
  ⨆ t : Fin n→ℕ, wordMass live p (n+1) (Fin.snoc t k)

theorem wordPartialDigit_total (live : List ℕ→B) (p : B) (hp : p≤treeSurvivor live [])
    (n : ℕ) : (⨆ k : ℕ,wordPartialDigit live p n k)=p := by
  let e := Fin.snocEquiv (n:=n) (fun _ => ℕ)
  refine Eq.trans ?_ (wordMass_total live p hp (n+1))
  rw [← e.iSup_comp,iSup_prod]
  rfl

theorem wordPartialDigit_le (live : List ℕ→B) (p : B) (n k : ℕ) :
    wordPartialDigit live p n k ≤ p :=
  iSup_le fun t => wordMass_le_start live p _ _

theorem wordPartialDigit_disjoint (live : List ℕ→B) (p : B) (n k l : ℕ) (ne : k≠l) :
    Disjoint (wordPartialDigit live p n k) (wordPartialDigit live p n l) := by
  rw [wordPartialDigit,wordPartialDigit,iSup_disjoint_iff]
  intro t
  rw [disjoint_iSup_iff]
  intro s
  refine wordMass_disjoint live p _ _ _ ?_
  intro eq
  exact ne (by simpa only [Fin.snoc_last] using congrFun eq (Fin.last n))

/-- A genuine total name; the all-zero fallback is used only on
the Boolean complement of the actual branch support. -/
noncomputable def actualBranchDigitPartition (live : List ℕ→B) (p : B)
    (hp : p≤treeSurvivor live []) : NamedClosedWitness.DigitPartition B where
  digit n k := wordPartialDigit live p n k ⊔ if k=0 then pᶜ else ⊥
  total := by
    intro n
    rw [iSup_sup_eq,wordPartialDigit_total live p hp]
    have h : (⨆ k : ℕ,if k=0 then pᶜ else ⊥) = pᶜ := by
      apply le_antisymm (iSup_le (fun k => by split <;> simp))
      simpa only [ite_true] using le_iSup (fun k : ℕ=>if k=0 then pᶜ else ⊥) 0
    rw [h,sup_compl_eq_top]
  unique := by
    intro n k l ne
    have dis (j : ℕ) : Disjoint (wordPartialDigit live p n j) pᶜ :=
      disjoint_compl_right_iff.mpr (wordPartialDigit_le live p n j)
    rw [disjoint_sup_left,disjoint_sup_right,disjoint_sup_right]
    refine ⟨⟨wordPartialDigit_disjoint live p n k l ne,?_⟩,⟨?_,?_⟩⟩
    · split
      · exact dis k
      · exact disjoint_bot_right
    · split
      · exact (dis l).symm
      · exact disjoint_bot_left
    · by_cases h : k=0
      · have hn : l≠0 := fun e => ne (h.trans e.symm)
        simp [h,hn]
      · simp [h]

theorem wordMass_le_actual_branch_digit (live : List ℕ→B) (p : B) (hp : p≤treeSurvivor live [])
    (n : ℕ) (t : Fin n→ℕ) (i : Fin n) :
    wordMass live p n t ≤ (actualBranchDigitPartition live p hp).digit i.val (t i) := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    refine Fin.lastCases ?_ (fun j => ?_) i
    · change wordMass live p (n+1) t ≤
        wordPartialDigit live p n (t (Fin.last n)) ⊔ _
      apply le_sup_of_le_left
      calc
        _ = wordMass live p (n+1) (Fin.snoc (Fin.init t) (t (Fin.last n))) := by
          rw [Fin.snoc_init_self]
        _ ≤ wordPartialDigit live p n (t (Fin.last n)) :=
          le_iSup (fun u : Fin n→ℕ => wordMass live p (n+1) (Fin.snoc u (t (Fin.last n)))) (Fin.init t)
    · exact (wordMass_le_init live p n t).trans (ih (Fin.init t) j)

end InvariantsUniversality.GregoryFragment.BooleanTreeRank

#print axioms InvariantsUniversality.GregoryFragment.BooleanTreeRank.wordMass_total
#print axioms InvariantsUniversality.GregoryFragment.BooleanTreeRank.actualBranchDigitPartition
#print axioms InvariantsUniversality.GregoryFragment.BooleanTreeRank.wordMass_le_actual_branch_digit
