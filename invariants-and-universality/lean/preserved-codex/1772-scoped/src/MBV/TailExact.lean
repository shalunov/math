import MBV.TailUnion

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 1400000
noncomputable section
universe u
namespace MixedBV
open Set Cardinal Ordinal Order EastonGround EastonBV EastonBV.Name SparseSpectrum

variable {P X : Type u} [Preorder P] {θ b : Cardinal.{u}}
local notation "B" => PosetRO P
local notation "I" => DeltaCount.Stage θ
local notation "J" => DeltaCount.Stage b

/-- Code a partial enumeration with one additional value for an unused
slot. On a roster's agreement event, totality and disjointness give both
directions of agreement after deleting that extra value. -/
theorem bank_exact (hb : ℵ₀ ≤ b) (fb : FunctionBank P I J b) (hx : #X ≤ b) :
    ∃ M : J → X → B, (∀ j, ShortMenu θ (M j)) ∧
      ∀ D : X → B, ShortMenu θ D →
        (⨆ j, ⨅ y, (D y ⇨ M j y) ⊓ (M j y ⇨ D y)) = ⊤ := by
  classical
  have size : #(Option X) ≤ #J := by
    rw [mk_option,show #J = b from mk_ord_toType _]
    exact Cardinal.add_le_of_le hb hx (one_le_aleph0.trans hb)
  obtain ⟨e⟩ := (Cardinal.le_def _ _).mp size
  obtain ⟨T,hT,full⟩ := function_roster hb fb
  let M (j : J) (x : X) := ⨆ i, T j i (e (some x))
  refine ⟨M,?_,?_⟩
  · intro j
    refine ⟨fun i x => T j i (e (some x)),?_,fun _ => rfl⟩
    intro i x y ne
    exact (hT j).2 i _ _ (e.injective.ne fun he => ne (Option.some.inj he))
  · intro D hD
    obtain ⟨g,single,exactD⟩ := hD
    let F (i : I) : Option X → B
      | none => (⨆ x, g i x)ᶜ
      | some x => g i x
    have partialSingle (i : I) (y z : Option X) (ne : y ≠ z) :
        Disjoint (F i y) (F i z) := by
      have dis : Disjoint (⨆ x, g i x) (⨆ x, g i x)ᶜ :=
        le_compl_iff_disjoint_right.mp le_rfl |>.symm
      rcases y with _|x <;> rcases z with _|y
      · exact (ne rfl).elim
      · exact (dis.mono_left (le_iSup (g i) y)).symm
      · exact dis.mono_left (le_iSup (g i) x)
      · exact single i x y (fun h => ne (congrArg some h))
    let f (i : I) := Function.extend e (F i) (fun _ => ⊥)
    have code (i : I) (x : Option X) : f i (e x) = F i x :=
      e.injective.extend_apply (F i) (fun _ => ⊥) x
    have hf : Functional f := by
      constructor
      · intro i
        apply top_unique
        apply (show (⨆ x, g i x) ⊔ (⨆ x, g i x)ᶜ = ⊤ from sup_compl_eq_top).ge.trans
        apply sup_le
        · exact iSup_le fun x => le_iSup_of_le (e (some x)) (code i (some x)).ge
        · exact le_iSup_of_le (e none) (code i none).ge
      · intro i v w ne
        by_cases hv : ∃ x, e x = v
        · obtain ⟨x,rfl⟩ := hv
          by_cases hw : ∃ y, e y = w
          · obtain ⟨y,rfl⟩ := hw
            rw [code,code]
            exact partialSingle i x y (fun he => ne (congrArg e he))
          · unfold f
            rw [Function.extend_apply' _ _ _ hw]
            exact disjoint_bot_right
        · unfold f
          rw [Function.extend_apply' _ _ _ hv]
          exact disjoint_bot_left
    apply top_unique
    apply (full f hf).ge.trans
    apply iSup_mono
    intro j
    let d := ⨅ i, ⨅ v, f i v ⇨ T j i v
    have forward (i : I) (v : J) : d ⊓ f i v ≤ T j i v :=
      le_himp_iff.mp ((iInf_le _ i).trans (iInf_le _ v))
    have back (i : I) (v : J) : d ⊓ T j i v ≤ f i v := by
      calc
        d ⊓ T j i v = (d ⊓ T j i v) ⊓ (⨆ w, f i w) := by rw [hf.1,inf_top_eq]
        _ ≤ f i v := by
          rw [inf_iSup_eq]
          apply iSup_le
          intro w
          rcases eq_or_ne v w with rfl|ne
          · exact inf_le_right
          apply le_trans _ bot_le
          apply le_trans _ (disjoint_iff_inf_le.mp ((hT j).2 i v w ne))
          exact le_inf (inf_le_left.trans inf_le_right)
            ((le_inf (inf_le_left.trans inf_le_left) inf_le_right).trans (forward i w))
    apply le_iInf
    intro x
    rw [← exactD x]
    apply le_inf
    · apply le_himp_iff.mpr
      rw [inf_iSup_eq]
      apply iSup_mono
      intro i
      have hc : f i (e (some x)) = g i x := code i (some x)
      rw [← hc]
      exact forward i _
    · apply le_himp_iff.mpr
      unfold M
      rw [inf_iSup_eq]
      exact iSup_mono fun i => (back i (e (some x))).trans_eq (code i (some x))

#print axioms bank_exact
end MixedBV
end
