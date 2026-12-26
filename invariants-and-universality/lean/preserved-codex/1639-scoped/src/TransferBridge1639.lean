import ExactTransfer1631
import Prepared1639

/-! §16.3.9. Use the unchanged exact transfer for the two independent
axes on κ. The lift makes both axes live in the universe of the public
W-name system. The ground and stage decoder domains are identical. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
open Cardinal IU.Root IU.Root.Packing IU.Root.Ch17.JointGroups.Boundary IU1631
open EastonBV
namespace IU1639
universe u

abbrev Axis := ULift.{u} (Fin 2)
abbrev square (κ : Cardinal.{u}) := table (fun _ : Axis.{u} => Slot κ)
variable {κ : Cardinal.{u}} {B : Type u} [CompleteBooleanAlgebra B]

theorem table_list (hk : ℵ₀ ≤ κ) (τ : Ordinal.{u}) :
    (square κ).ground κ τ ↔ ArrayNumber 2 κ κ (Slot κ) ≤ τ.card := by
  let : Nonempty (Slot κ) := slot_nonempty hk
  rw [square, table_iff, ← arrayCover_iff_number hk le_rfl]
  constructor
  · rintro ⟨L,hL⟩
    let T (i : τ.ToType) : IU.Root.Packing.Array 2 κ (Slot κ) :=
      fun v => L i (fun j => v j.down)
    refine ⟨Set.range T,mk_range_le.trans_eq (mk_toType τ),fun A => ?_⟩
    obtain ⟨i,l,h⟩ := hL (fun x => A (fun j => x ⟨j⟩))
    exact ⟨T i,⟨i,rfl⟩,fun j => l ⟨j⟩,fun x => (h (fun j => x j.down)).symm⟩
  · rintro ⟨T,hT,hcov⟩
    obtain ⟨F,hF,_⟩ := hcov (fun _ => zeroSlot hk)
    let : Nonempty T := ⟨⟨F,hF⟩⟩
    obtain ⟨e⟩ := (Cardinal.le_def T τ.ToType).mp (hT.trans_eq (mk_toType τ).symm)
    refine ⟨fun i x => (Function.invFun e i).val (fun j => x ⟨j⟩),fun A => ?_⟩
    obtain ⟨H,hH,l,hl⟩ := hcov (fun x => A (fun j => x j.down))
    let s : T := ⟨H,hH⟩
    refine ⟨e s,fun j => l j.down,fun x => ?_⟩
    change A x = (Function.invFun e (e s)).val (fun j => l j (x ⟨j⟩))
    rw [Function.leftInverse_invFun e.injective s]
    exact (hl (fun j => x ⟨j⟩)).symm

theorem ground_one (hk : ℵ₀ ≤ κ) (h : HypothesisA κ) :
    (square κ).ground κ (1 : Cardinal.{u}).ord := by
  let : Nonempty (Slot κ) := slot_nonempty hk
  obtain ⟨_,F,hF⟩ := h
  apply (table_list hk _).mpr
  rw [card_ord]
  exact (arrayCover_iff_number hk le_rfl _).mp
    ⟨{F},(mk_singleton _).le,fun A => ⟨F,rfl,hF A⟩⟩

theorem stage_decoder [Nontrivial B] (hk : ℵ₀ ≤ κ) (h : HypothesisA κ)
    (hd : DensityLE B κ) (hc : CCC B) :
    Result B κ ∧ ∃ L : Name B,
      (square κ).coversTruth κ (1 : Cardinal.{u}).ord L = ⊤ := by
  have ht := (((exactTransfer κ hk).1 B).2.2 hd).2 hc h.1
  exact ⟨ht,(ht.systems (square κ)).ascend _ (ground_one hk h)⟩

/-- The single named decoder and the numerical bound for all countable
sequences of κ-colour names. The count uses the original public Index. -/
theorem stage_from_graph [Nontrivial B] (ch : (2 : Cardinal.{u}) ^ ℵ₀ = ℵ₁)
    (G : GraphCode (ℵ_ 2 : Cardinal.{u}))
    (hg : ∀ X : GraphCode (ℵ_ 2 : Cardinal.{u}), Nonempty (X.graph ↪g G.graph))
    (hd : DensityLE B (ℵ_ 2)) (hc : CCC B) :
    #(ℕ → IU1632.Index B (Slot (ℵ_ 2))) = ℵ_ 2 ∧
    ∃ L : Name B, (square (ℵ_ 2)).coversTruth (ℵ_ 2) (1 : Cardinal.{u}).ord L = ⊤ := by
  obtain ⟨ht,hL⟩ := stage_decoder second_regular.1 (prepared ch G hg) hd hc
  refine ⟨?_,hL⟩
  rw [mk_arrow, lift_uzero, mk_nat, lift_aleph0]
  exact (congrArg (fun c : Cardinal.{u} => c ^ ℵ₀) ht.count).trans (ch_power ch)
end IU1639
