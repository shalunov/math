module
public import SKColdPhysicalTraceSwitch

@[expose] public section
noncomputable section
open Finset Filter Topology
open scoped Classical ENNReal BigOperators
namespace SKCold.Current

variable {E C L : Type} [Fintype E] {r : ℕ}

/-- The class key contains the deterministic test transcript and exactly the
original counts outside the two queried label sets. Tested counts are erased
individually because their combined count is already part of the log. -/
abbrev TraceClass (E L : Type) (r : ℕ) :=
  (TraceState E (ZMod r) × List (TestLog E (ZMod r))) × (L → ℕ) × (E → ℕ)

def seenLeft (orbit : E → Orbit r) (tag : E → C) (lineLabel : L ↪ TaggedLineKey C)
    (rows : List (TestLog E (ZMod r))) (e : L) :=
  ∃ q∈rows, lineLabel e=taggedKey orbit tag q

def seenRight (rows : List (TestLog E (ZMod r))) (e : E) : Prop :=
  ∃ q∈rows, e=q.2.1

def taggedClass (orbit : E → Orbit r) (tag : E → C) (lineLabel : L ↪ TaggedLineKey C)
    (p : (L → ℕ) × (E → ℕ)) : TraceClass E L r :=
  let trace := taggedLog orbit tag (embedCurrent lineLabel p.1) p.2
  (trace,fun e => if seenLeft orbit tag lineLabel trace.2 e then 0 else p.1 e,
    fun e => if seenRight trace.2 e then 0 else p.2 e)

section Key
variable (orbit : E → Orbit r) (tag : E → C)
    (hloop : ∀ e,(orbit e).finish ≠ (orbit e).start)
    (hOT : Function.Injective (fun e => (orbit e,tag e)))
    (lineLabel : L ↪ TaggedLineKey C) (m : L → ℕ) (n : E → ℕ)
    (hL : ∀ i : actualSlots orbit tag lineLabel m n,
      ∃ e : L, lineLabel e=slotKey orbit tag lineLabel m n i)

theorem seenLeft_iff_range (e : L) :
    seenLeft orbit tag lineLabel (actualRows orbit tag lineLabel m n) e ↔
      e∈Set.range (actualLeft orbit tag hloop hOT lineLabel m n hL) := by
  constructor
  · rintro ⟨q,hq,hq'⟩
    obtain ⟨i,rfl⟩ := List.get_of_mem hq
    exact ⟨i,lineLabel.injective ((actualLeft_key orbit tag hloop hOT lineLabel m n hL i).trans hq'.symm)⟩
  · rintro ⟨i,rfl⟩
    exact ⟨_,List.get_mem _ i,actualLeft_key orbit tag hloop hOT lineLabel m n hL i⟩

theorem seenRight_iff_range (e : E) :
    seenRight (actualRows orbit tag lineLabel m n) e ↔
      e∈Set.range (actualRight orbit tag lineLabel m n) := by
  constructor
  · rintro ⟨q,hq,hq'⟩
    obtain ⟨i,rfl⟩ := List.get_of_mem hq
    exact ⟨i,hq'.symm⟩
  · rintro ⟨i,rfl⟩
    exact ⟨_,List.get_mem _ i,rfl⟩

/-- Exact equivalence between one canonical global class and the finite
colored-query fiber. No duplicate class index or omitted independent currents. -/
theorem taggedClass_eq_iff (p : (L → ℕ) × (E → ℕ)) :
    taggedClass orbit tag lineLabel p=taggedClass orbit tag lineLabel (m,n) ↔
      (actualPairedTrace orbit tag hloop hOT lineLabel m n hL).matches p := by
  let D := actualPairedTrace orbit tag hloop hOT lineLabel m n hL
  change _ ↔ D.matches (p.1,p.2)
  have hM := actualPairedTrace_matches_iff orbit tag hloop hOT lineLabel m n hL p.1 p.2
  dsimp only at hM
  rw [hM]
  constructor
  · intro h
    have ht : taggedLog orbit tag (embedCurrent lineLabel p.1) p.2 =
        taggedLog orbit tag (embedCurrent lineLabel m) n := congrArg Prod.fst h
    refine ⟨ht,?_,?_⟩
    · intro e he
      have h0 : ¬seenLeft orbit tag lineLabel (actualRows orbit tag lineLabel m n) e :=
        fun q => he ((seenLeft_iff_range orbit tag hloop hOT lineLabel m n hL e).mp q)
      have h' := congrArg (fun k : TraceClass E L r => k.2.1 e) h
      change (if seenLeft orbit tag lineLabel (taggedLog orbit tag (embedCurrent lineLabel p.1) p.2).2 e
          then 0 else p.1 e) = (if seenLeft orbit tag lineLabel (actualRows orbit tag lineLabel m n) e
          then 0 else m e) at h'
      simp only [ht,if_neg h0] at h'
      exact h'
    · intro e he
      have h0 : ¬seenRight (actualRows orbit tag lineLabel m n) e :=
        fun q => he ((seenRight_iff_range orbit tag lineLabel m n e).mp q)
      have h' := congrArg (fun k : TraceClass E L r => k.2.2 e) h
      change (if seenRight (taggedLog orbit tag (embedCurrent lineLabel p.1) p.2).2 e
          then 0 else p.2 e) = (if seenRight (actualRows orbit tag lineLabel m n) e
          then 0 else n e) at h'
      simp only [ht,if_neg h0] at h'
      exact h'
  · rintro ⟨ht,hm,hn⟩
    unfold taggedClass
    rw [ht]
    apply Prod.ext
    · rfl
    · apply Prod.ext
      · funext e
        by_cases he : e∈Set.range D.left
        · have he' := (seenLeft_iff_range orbit tag hloop hOT lineLabel m n hL e).mpr he
          simp only [if_pos he']
        · have he' : ¬seenLeft orbit tag lineLabel (actualRows orbit tag lineLabel m n) e :=
            fun h => he ((seenLeft_iff_range orbit tag hloop hOT lineLabel m n hL e).mp h)
          simp only [if_neg he']
          exact hm e he
      · funext e
        by_cases he : e∈Set.range D.right
        · have he' := (seenRight_iff_range orbit tag lineLabel m n e).mpr he
          simp only [if_pos he']
        · have he' : ¬seenRight (actualRows orbit tag lineLabel m n) e :=
            fun h => he ((seenRight_iff_range orbit tag lineLabel m n e).mp h)
          simp only [if_neg he']
          exact hn e he

def actualKeyFiberEquiv :
    UpCount (actualPairedTrace orbit tag hloop hOT lineLabel m n hL).cap ≃
      {p : (L → ℕ) × (E → ℕ) // taggedClass orbit tag lineLabel p=taggedClass orbit tag lineLabel (m,n)} :=
  (actualPairedTrace orbit tag hloop hOT lineLabel m n hL).fiberEquiv.trans
    { toFun := fun p => ⟨p.val,(taggedClass_eq_iff orbit tag hloop hOT lineLabel m n hL p.val).mpr p.property⟩
      invFun := fun p => ⟨p.val,(taggedClass_eq_iff orbit tag hloop hOT lineLabel m n hL p.val).mp p.property⟩
      left_inv := fun _ => Subtype.ext rfl
      right_inv := fun _ => Subtype.ext rfl }

set_option maxHeartbeats 1200000 in
/-- The literal global class mass is its exact finite weight on the
queried-count fibre. This identifies one term of the eventual disjoint sum. -/
theorem actualKeyFiber_mass [Fintype L] (J : L → ℝ) (K : E → ℝ)
    (hJ : ∀ e, 0≤J e) (hK : ∀ e, 0≤K e) (P : (L → ℕ) × (E → ℕ) → Prop) :
    let D := actualPairedTrace orbit tag hloop hOT lineLabel m n hL
    (∑' p : {p : (L → ℕ) × (E → ℕ) // taggedClass orbit tag lineLabel p=
      taggedClass orbit tag lineLabel (m,n)},
      ENNReal.ofReal (if P p.val then currentW J p.val.1 * currentW K p.val.2 else 0)) =
        ENNReal.ofReal (D.filteredMass J K (fun u => P (D.build u))) := by
  let D := actualPairedTrace orbit tag hloop hOT lineLabel m n hL
  change _=ENNReal.ofReal (D.filteredMass J K (fun u => P (D.build u)))
  rw [←(actualKeyFiberEquiv orbit tag hloop hOT lineLabel m n hL).tsum_eq,tsum_fintype]
  unfold PairedTrace.filteredMass
  rw [ENNReal.ofReal_sum_of_nonneg]
  · exact Finset.sum_congr (by ext u; simp) (fun _ _ => rfl)
  · intro u _
    split
    · exact mul_nonneg (currentW_nonneg hJ _) (currentW_nonneg hK _)
    · exact le_rfl

end Key
end SKCold.Current
end

#print axioms SKCold.Current.taggedClass_eq_iff
#print axioms SKCold.Current.actualKeyFiber_mass
