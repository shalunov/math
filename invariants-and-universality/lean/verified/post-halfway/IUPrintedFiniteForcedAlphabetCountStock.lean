import IUPrintedTheorem453Stock
import IUPrintedFiniteAdjacencyStock
import Mathlib.Data.Finset.Sort

universe u
namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000

def printedAdjacentRanks {a : Ordinal.{u}} (T : Set (Rank a)) : Set (Rank a) :=
  {r | r∈T ∧ ∃ q∈T,q.1=r.1+1}

private def printedForcedAlphabet_encode {a : Ordinal.{u}} (T : Set (Rank a)) :
    (Bool×T)⊕printedAdjacentRanks T → PrintedForcedAlphabet T
  | .inl (false,r) => ⟨⟨(r.1,.incomparable),Or.inl (by nofun)⟩,r.2,by nofun⟩
  | .inl (true,r) => ⟨⟨(r.1,.good),Or.inl (by nofun)⟩,r.2,by nofun⟩
  | .inr r => ⟨⟨(r.1,.bad),Or.inr (by
      obtain ⟨q,_,h⟩ := r.2.2
      exact h ▸ q.2)⟩,r.2.1,fun _=>r.2.2⟩

private theorem printedForcedAlphabet_encode_injective {a : Ordinal.{u}} (T : Set (Rank a)) :
    Injective (printedForcedAlphabet_encode T) := by
  intro x y h
  have k := congrArg (fun t : PrintedForcedAlphabet T=>t.1.1.1) h
  have s := congrArg (fun t : PrintedForcedAlphabet T=>t.1.1.2) h
  rcases x with ⟨a,r⟩|r <;> rcases y with ⟨b,q⟩|q
  · cases a <;> cases b
    · exact congrArg Sum.inl (Prod.ext rfl (Subtype.ext k))
    · cases s
    · cases s
    · exact congrArg Sum.inl (Prod.ext rfl (Subtype.ext k))
  · cases a <;> cases s
  · cases b <;> cases s
  · exact congrArg Sum.inr (Subtype.ext k)

private theorem printedForcedAlphabet_encode_surjective {a : Ordinal.{u}} (T : Set (Rank a)) :
    Surjective (printedForcedAlphabet_encode T) := by
  intro v
  have inT := v.2.1
  cases e : v.1.1.2 with
  | incomparable =>
    refine ⟨.inl (false,⟨v.1.1.1,inT⟩),?_⟩
    exact Subtype.ext (Subtype.ext (Prod.ext rfl e.symm))
  | good =>
    refine ⟨.inl (true,⟨v.1.1.1,inT⟩),?_⟩
    exact Subtype.ext (Subtype.ext (Prod.ext rfl e.symm))
  | bad =>
    refine ⟨.inr ⟨v.1.1.1,inT,v.2.2 e⟩,?_⟩
    exact Subtype.ext (Subtype.ext (Prod.ext rfl e.symm))

def printedForcedAlphabet_equiv {a : Ordinal.{u}} (T : Set (Rank a)) :
    ((Bool×T)⊕printedAdjacentRanks T)≃PrintedForcedAlphabet T :=
  Equiv.ofBijective _ ⟨printedForcedAlphabet_encode_injective T,printedForcedAlphabet_encode_surjective T⟩

theorem printedForcedAlphabet_finite_card {a : Ordinal.{u}} [Finite (Rank a)] (T : Set (Rank a)) :
    (PrintedForcedAlphabet T).ncard=2*T.ncard+(printedAdjacentRanks T).ncard := by
  have h := Nat.card_congr (printedForcedAlphabet_equiv T).symm
  change _=Nat.card ((Bool×T)⊕printedAdjacentRanks T) at h
  rw [Nat.card_sum,Nat.card_prod] at h
  simpa using h

def printedRankNumber (n : ℕ) (r : Rank (n : Ordinal.{u})) : ℕ :=
  ((printedFiniteRankOrderIso n).symm r).1

theorem printedRankNumber_cast (n : ℕ) (r : Rank (n : Ordinal.{u})) :
    (printedRankNumber n r : Ordinal.{u})=r.1 :=
  congrArg Subtype.val ((printedFiniteRankOrderIso n).apply_symm_apply r)

theorem printedRankNumber_injective (n : ℕ) :
    Injective (printedRankNumber.{u} n) := by
  intro r s h
  apply Subtype.ext
  exact (printedRankNumber_cast n r).symm.trans
    ((congrArg (fun k : ℕ=>(k : Ordinal.{u})) h).trans (printedRankNumber_cast n s))

theorem printedRankNumber_at (n : ℕ) (r : Fin n) :
    printedRankNumber n (printedFiniteRank n r)=r.1 :=
  congrArg Fin.val ((printedFiniteRankOrderIso n).symm_apply_apply r)

theorem printedRankNumber_step_iff (n : ℕ) (q r : Rank (n : Ordinal.{u})) :
    printedRankNumber n q=printedRankNumber n r+1 ↔ q.1=r.1+1 := by
  have H : ((printedRankNumber n r+1 : ℕ) : Ordinal.{u})=r.1+1 := by
    rw [Nat.cast_add,Nat.cast_one,printedRankNumber_cast]
  rw [←printedRankNumber_cast n q,←H]
  exact Nat.cast_inj.symm

private theorem printedFiniteRankSetFinite (n : ℕ) (T : Set (Rank (n : Ordinal.{u}))) : T.Finite :=
  let _ : Finite (Rank (n : Ordinal.{u})) := Finite.of_injective (printedFiniteRankOrderIso n).symm
    (printedFiniteRankOrderIso n).symm.injective
  Set.toFinite _

def printedFiniteRankFinset (n : ℕ) (T : Set (Rank (n : Ordinal.{u}))) : Finset ℕ :=
  (printedFiniteRankSetFinite n T).toFinset.image (printedRankNumber n)

theorem printedFiniteRankFinset_mem (n : ℕ) (T : Set (Rank (n : Ordinal.{u}))) (i : ℕ) :
    i∈printedFiniteRankFinset n T ↔ ∃ r∈T,printedRankNumber n r=i := by
  simp [printedFiniteRankFinset]

theorem printedFiniteRankFinset_sub (n : ℕ) (T : Set (Rank (n : Ordinal.{u}))) :
    printedFiniteRankFinset n T⊆Finset.range n := by
  intro i hi
  obtain ⟨r,_,rfl⟩ := (printedFiniteRankFinset_mem n T i).mp hi
  exact Finset.mem_range.mpr ((printedFiniteRankOrderIso n).symm r).2

theorem printedFiniteRankFinset_card (n : ℕ) (T : Set (Rank (n : Ordinal.{u}))) :
    (printedFiniteRankFinset n T).card=T.ncard := by
  unfold printedFiniteRankFinset
  rw [Finset.card_image_of_injOn (printedRankNumber_injective n).injOn]
  exact T.ncard_eq_toFinset_card _ |>.symm

theorem printedFiniteRankFinset_adjacent (n : ℕ) (T : Set (Rank (n : Ordinal.{u}))) :
    printedFiniteRankFinset n (printedAdjacentRanks T)=printedAdjacentPositions (printedFiniteRankFinset n T) := by
  ext i
  rw [printedAdjacentPositions,Finset.mem_filter,printedFiniteRankFinset_mem,printedFiniteRankFinset_mem,
    printedFiniteRankFinset_mem]
  constructor
  · rintro ⟨r,⟨hr,⟨q,hq,e⟩⟩,rfl⟩
    exact ⟨⟨r,hr,rfl⟩,⟨q,hq,(printedRankNumber_step_iff n q r).mpr e⟩⟩
  · rintro ⟨⟨r,hr,e⟩,⟨q,hq,e'⟩⟩
    exact ⟨r,⟨hr,⟨q,hq,(printedRankNumber_step_iff n q r).mp (e'.trans (by rw [e]))⟩⟩,e⟩

theorem printedFinite_forcedAlphabet_count_lower (m n : ℕ)
    (T : Set (Rank (n : Ordinal.{u}))) (hT : Nonempty (T ≃o Rank (m : Ordinal.{u}))) :
    2*m+(2*m-n-1) ≤ (PrintedForcedAlphabet T).ncard := by
  let _ : Finite (Rank (n : Ordinal.{u})) := Finite.of_injective (printedFiniteRankOrderIso n).symm
    (printedFiniteRankOrderIso n).symm.injective
  obtain ⟨e⟩ := hT
  have eT : T.ncard=m := (Nat.card_congr (e.trans (printedFiniteRankOrderIso m).symm).toEquiv).trans (by simp)
  rw [printedForcedAlphabet_finite_card,eT]
  have H := printed_adjacent_positions_lower _ (printedFiniteRankFinset_sub n T)
  rw [printedFiniteRankFinset_card,eT,←printedFiniteRankFinset_adjacent,printedFiniteRankFinset_card] at H
  omega

theorem printedFinite_forcedAlphabet_count_attained (m n : ℕ) (h : m≤n) :
    ∃ T : Set (Rank (n : Ordinal.{u})),Nonempty (T ≃o Rank (m : Ordinal.{u})) ∧
      (PrintedForcedAlphabet T).ncard=2*m+(2*m-n-1) := by
  let _ : Finite (Rank (n : Ordinal.{u})) := Finite.of_injective (printedFiniteRankOrderIso n).symm
    (printedFiniteRankOrderIso n).symm.injective
  obtain ⟨B,subB,cardB,adjB⟩ := printed_adjacent_positions_attained m n h
  let T : Set (Rank (n : Ordinal.{u})) := {r | printedRankNumber n r∈B}
  have eB : printedFiniteRankFinset n T=B := by
    ext i
    rw [printedFiniteRankFinset_mem]
    constructor
    · rintro ⟨r,hr,rfl⟩
      exact hr
    · intro hi
      let p : Fin n := ⟨i,Finset.mem_range.mp (subB hi)⟩
      let r := printedFiniteRank n p
      have H : printedRankNumber n r=i := printedRankNumber_at n p
      exact ⟨r,(show printedRankNumber n r∈B from H.symm ▸ hi),H⟩
  have hT : T.ncard=m := (printedFiniteRankFinset_card n T).symm.trans (eB ▸ cardB)
  let _ : Fintype T := Fintype.ofFinite _
  have hCard : Fintype.card T=m := by simpa only [←Nat.card_coe_set_eq,Nat.card_eq_fintype_card] using hT
  let e := (Fintype.orderIsoFinOfCardEq T hCard).symm.trans (printedFiniteRankOrderIso m)
  refine ⟨T,⟨e⟩,?_⟩
  rw [printedForcedAlphabet_finite_card,hT,←printedFiniteRankFinset_card n (printedAdjacentRanks T),
    printedFiniteRankFinset_adjacent,eB,adjB]

end
end InvariantsUniversality.Chapter4.Interval

#print axioms InvariantsUniversality.Chapter4.Interval.printedFinite_forcedAlphabet_count_attained
