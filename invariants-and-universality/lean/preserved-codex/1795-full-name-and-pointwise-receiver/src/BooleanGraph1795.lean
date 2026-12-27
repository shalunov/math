import CardinalValue1795

/-! Compile an array of Boolean bit predicates into a genuine full
function name. Finiteness is required only for the tuple argument. -/
noncomputable section
namespace IU1795.Full
open Cardinal EastonBV EastonBV.Name EastonBV.SetFormula IU1631 IU1632 IU1794 IU1794.Extension
open IU1794.Extension.Internal IU1794.Extension.Internal.Full
universe u
variable {Ω X Y Z I : Type u} {κ θ q : Cardinal.{u}} {w : Ω}
variable {B : Type u} [CompleteBooleanAlgebra B]
variable {A C : Name B} {k : X → Name B}

structure Keys (A : Name B) (k : X → Name B) : Prop where
  range : ∀ z, mem z A = ⨆ i, beq z (k i)
  sep : ∀ i j, i ≠ j → beq (k i) (k j) = ⊥

def assemble (k f : X → Name B) : Name B :=
  .sup X (fun i => pair (k i) (f i)) (fun _ => ⊤)

namespace Keys
variable (s : Keys A k)
include s

theorem inDomain (i : X) : mem (k i) A = ⊤ := by
  rw [s.range]
  exact top_unique (le_iSup_of_le i (beq_refl _).ge)

theorem nameRead (f : X → Name B) (i : X) (y : Name B) :
    mem (pair (k i) y) (assemble k f) = beq y (f i) := by
  change (⨆ j, (⊤ : B) ⊓ beq (pair (k i) y) (pair (k j) (f j))) = _
  simp only [top_inf_eq,canonicalPair_beq_eq]
  apply le_antisymm
  · refine iSup_le fun j => ?_
    by_cases e : i = j
    · subst j
      exact inf_le_right
    · rw [s.sep i j e,bot_inf_eq]
      exact bot_le
  · exact le_iSup_of_le i (by rw [beq_refl,top_inf_eq])

theorem nameTyped (f : X → Name B) (hf : ∀ i, mem (f i) C = ⊤) :
    mem (assemble k f) (space A C) = ⊤ := by
  rw [space,mem_cut _ _ (functional_congr A C),mem_powers]
  apply top_unique
  refine le_inf (le_iInf fun i => le_himp_iff.mpr ?_) ?_
  · change X at i
    change ⊤ ⊓ (⊤ : B) ≤ mem (pair (k i) (f i)) (product A C)
    rw [pair_mem_product,s.inDomain,hf]
  · unfold functional
    refine le_iInf fun x => le_himp_iff.mpr ?_
    rw [top_inf_eq,s.range]
    refine iSup_le fun i => le_inf ?_ (le_iInf fun y => le_iInf fun z => le_himp_iff.mpr ?_)
    · refine le_iSup_of_le (f i) ?_
      rw [hf,top_inf_eq]
      have h : mem (pair (k i) (f i)) (assemble k f) = ⊤ := by rw [s.nameRead,beq_refl]
      exact (le_inf (pair_congr (beq_symm _ _).le (le_top.trans (beq_refl _).ge))
        (le_top.trans h.ge)).trans (mem_congr_item _ _ _)
    · have step (a : Name B) : beq x (k i) ⊓ mem (pair x a) (assemble k f) ≤ beq a (f i) :=
        ((le_inf (pair_congr inf_le_left (le_top.trans (beq_refl _).ge))
          inf_le_right).trans (mem_congr_item _ _ _)).trans_eq (s.nameRead f i a)
      exact (le_inf ((inf_le_inf_left _ inf_le_left).trans (step y))
        (((inf_le_inf_left _ inf_le_right).trans (step z)).trans_eq
          (beq_symm _ _))).trans (beq_trans _ _ _)

end Keys

theorem keyDirectory (B I : Type u) [CompleteBooleanAlgebra B] :
    Keys (keys B I) (keyName B : I → Name B) := by
  refine ⟨checkedCarrier_mem _,fun i j h => ?_⟩
  unfold keyName
  rw [check_beq,ite_eq_right (fun e => h (Raw.label_inj i j e))]

theorem lengthDirectory (B : Type u) [CompleteBooleanAlgebra B] (o : Ordinal.{u}) :
    Keys (lengthName B o) (indexName B o) := by
  refine ⟨checkedRoster_mem o,fun i j h => ?_⟩
  unfold indexName
  rw [check_beq,ite_eq_right (fun e => h (ordLabel_inj _ i j e))]

def tupleKey (B : Type u) [CompleteBooleanAlgebra B] (t : I → Color κ) :=
  graph (fun i => checked B (t i))

theorem tupleDirectory (B I : Type u) [CompleteBooleanAlgebra B] [Fintype I] (κ : Cardinal.{u}) :
    Keys (inputs B I κ) (tupleKey B : (I → Color κ) → Name B) := by
  constructor
  · intro z
    apply le_antisymm
    · apply reflect
      filter_upwards [frame (B := B) (I := I) κ,own z] with M hf hz G h
      obtain ⟨u,hu⟩ := (hf G).input_full hz h
      exact G.mono (le_iSup _ (fun i => (u i).val)) hu
    · refine iSup_le fun t => ?_
      have h : mem (tupleKey B t) (inputs B I κ) = ⊤ :=
        (keyDirectory B I).nameTyped (fun i => checked B (t i))
          (fun i => checkedRoster_mem_at κ.ord (t i))
      exact (le_inf (beq_symm _ _).le (le_top.trans h.ge)).trans (mem_congr_item _ _ _)
  · intro t v ne
    obtain ⟨i,hi⟩ := Function.ne_iff.mp ne
    unfold tupleKey
    rw [graph_eq]
    exact bot_unique ((iInf_le _ i).trans (IU1631.distinct hi).le)

end IU1795.Full
