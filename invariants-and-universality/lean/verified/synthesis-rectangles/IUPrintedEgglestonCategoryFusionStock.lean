import IUCantorFiniteParentTapesStock
import IUPrintedCompactRectangleCriterionStock

namespace InvariantsUniversality.Chapter4.Eggleston
open Set Filter Topology MeasureTheory MeasurableSpace ProbabilityTheory Function
open JPCube (fairHaar)
open scoped Classical Topology ProbabilityTheory ENNReal
noncomputable section

theorem cantor_eventually_cylinder_subset_open {U : Set Cantor} (hU : IsOpen U)
    {x : Cantor} (hx : x∈U) :
    ∀ᶠ L : ℕ in atTop, PiNat.cylinder x L⊆U := by
  obtain ⟨n,hn⟩ := cantorCylinder_subset_open hU hx
  exact (eventually_ge_atTop n).mono fun L hL => (PiNat.cylinder_anti x hL).trans hn

theorem cantor_eventually_product_cylinders_subset_open {U : Set (Cantor×Cantor)}
    (hU : IsOpen U) {a b : Cantor} (h : (a,b)∈U) :
    ∀ᶠ L : ℕ in atTop, PiNat.cylinder a L ×ˢ PiNat.cylinder b L ⊆ U := by
  obtain ⟨V,W,hV,hW,ha,hb,hVW⟩ := isOpen_prod_iff.mp hU a b h
  filter_upwards [cantor_eventually_cylinder_subset_open hV ha,
    cantor_eventually_cylinder_subset_open hW hb] with L hL hL'
  exact (Set.prod_mono hL hL').trans hVW

theorem category_anchor_advance {A : Set Cantor} {P : Set (Cantor×Cantor)}
    (hA : A∈residual Cantor) (hP : P∈residual (Cantor×Cantor)) (hSymm : SwapInvariant P)
    (hRow : ∀ a∈A, {b | (a,b)∈P} ∈ residual Cantor)
    (S : Finset Cantor) (hSA : (↑S : Set Cantor)⊆A)
    (hSP : ∀ x∈S, ∀ y∈S, x≠y → (x,y)∈P) (L : ℕ) :
    ∃ T : Finset Cantor, (↑T : Set Cantor)⊆A ∧
      (∀ x∈T, ∀ y∈T, x≠y → (x,y)∈P) ∧ FiniteAnchorAdvance S T L := by
  let J := (↑S : Type) × Fin 4
  let W := ParentOddTapes (↑S : Type)
  let child (u : J) (ω : W) := freshCantorChild L Subtype.val u ω
  have mV : ∀ᵇ ω : W, ∀ u : J, child u ω∈A := eventually_countable_forall.mpr fun u =>
    (tendsto_residual_of_isOpenMap (freshCantorChild_continuous L Subtype.val u)
      (freshCantorChild_open L Subtype.val u)).eventually hA
  have mE : ∀ᵇ ω : W, ∀ a : ↑S, ∀ u : J, (a.val,child u ω)∈P :=
    eventually_countable_forall.mpr fun a => eventually_countable_forall.mpr fun u =>
      (tendsto_residual_of_isOpenMap (freshCantorChild_continuous L Subtype.val u)
        (freshCantorChild_open L Subtype.val u)).eventually (hRow a.val (hSA a.property))
  have mF : ∀ᵇ ω : W, ∀ u v : J, u≠v → (child u ω,child v ω)∈P :=
    eventually_countable_forall.mpr fun u => eventually_countable_forall.mpr fun v => by
      by_cases huv : u≠v
      · exact ((tendsto_residual_of_isOpenMap (freshCantorPair_continuous L Subtype.val u v)
          (freshCantorPair_open L Subtype.val huv)).eventually hP).mono fun _ h _=>h
      · exact Eventually.of_forall fun _ h => (huv h).elim
  obtain ⟨ω,hωV,hωE,hωF⟩ := (dense_of_mem_residual (mV.and (mE.and mF))).nonempty
  let T := S ∪ freshFinset S L ω
  refine ⟨T,?_,?_,freshFinset_advance S L ω⟩
  · intro x hx
    rcases Finset.mem_union.mp hx with h|h
    · exact hSA h
    · obtain ⟨u,_,rfl⟩ := Finset.mem_image.mp h
      exact hωV u
  · intro x hx y hy hne
    rcases Finset.mem_union.mp hx with hx|hx <;> rcases Finset.mem_union.mp hy with hy|hy
    · exact hSP x hx y hy hne
    · obtain ⟨v,_,rfl⟩ := Finset.mem_image.mp hy
      exact hωE ⟨x,hx⟩ v
    · obtain ⟨u,_,rfl⟩ := Finset.mem_image.mp hx
      exact (hSymm _).mp (hωE ⟨y,hy⟩ u)
    · obtain ⟨u,_,rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨v,_,rfl⟩ := Finset.mem_image.mp hy
      exact hωF u v (fun e=>hne (congrArg (fun w=>child w ω) e))

structure CategoryAnchorState (A : Set Cantor) (P : Set (Cantor×Cantor)) where
  anchors : Finset Cantor
  live : anchors.Nonempty
  good : (↑anchors : Set Cantor)⊆A
  edges : ∀ a∈anchors, ∀ b∈anchors, a≠b → (a,b)∈P

theorem category_anchor_width {A : Set Cantor} {P : Set (Cantor×Cantor)}
    (S : CategoryAnchorState A P)
    {U : Set Cantor} (hU : IsOpen U) (hAU : (↑S.anchors : Set Cantor)⊆U)
    {V : Set (Cantor×Cantor)} (hV : IsOpen V) (hPV : P⊆V) (q : ℕ) :
    ∃ L≥q, (∀ a∈S.anchors, PiNat.cylinder a L⊆U) ∧
      (∀ a∈S.anchors, ∀ b∈S.anchors, a≠b → PiNat.cylinder a L ×ˢ PiNat.cylinder b L⊆V) := by
  have h1 := S.anchors.eventually_all.mpr fun a ha =>
    cantor_eventually_cylinder_subset_open hU (hAU ha)
  have h2 : ∀ᶠ L : ℕ in atTop, ∀ a∈S.anchors, ∀ b∈S.anchors, a≠b →
      PiNat.cylinder a L ×ˢ PiNat.cylinder b L ⊆ V :=
    S.anchors.eventually_all.mpr fun a ha =>
      S.anchors.eventually_all.mpr fun b hb => by
        by_cases hab : a≠b
        · exact (cantor_eventually_product_cylinders_subset_open hV
            (hPV (S.edges a ha b hb hab))).mono fun _ h _=>h
        · exact Eventually.of_forall fun _ h => (hab h).elim
  exact ((eventually_ge_atTop q).and (h1.and h2)).exists

/-- Always use the same admissible physical anchor set; the separate open targets can vary by stage. -/
theorem category_anchor_fusion {A : Set Cantor} {P : Set (Cantor×Cantor)}
    (hA : A∈residual Cantor) (hP : P∈residual (Cantor×Cantor)) (hSymm : SwapInvariant P)
    (hRow : ∀ a∈A, {b | (a,b)∈P} ∈ residual Cantor)
    (C : Set Cantor) (oC : IsOpen C) (nC : C.Nonempty)
    (U : ℕ→Set Cantor) (oU : ∀ n, IsOpen (U n)) (aU : ∀ n, A⊆U n)
    (V : ℕ→Set (Cantor×Cantor)) (oV : ∀ n, IsOpen (V n)) (pV : ∀ n, P⊆V n) :
    ∃ F : CantorFusion, Monotone F.width ∧
      (∀ n a, a∈F.anchors n → PiNat.cylinder a (F.width n)⊆U n∩C) ∧
      (∀ n a, a∈F.anchors n → ∀ b∈F.anchors n, a≠b →
        PiNat.cylinder a (F.width n) ×ˢ PiNat.cylinder b (F.width n) ⊆ V n) := by
  let Good := {S : CategoryAnchorState A P // (↑S.anchors : Set Cantor)⊆C}
  have hExistsL (n q : ℕ) (S : Good) :=
    category_anchor_width S.val ((oU n).inter oC)
      (show (↑S.val.anchors : Set Cantor)⊆U n∩C from fun a ha=>⟨aU n (S.val.good ha),S.property ha⟩)
      (oV n) (pV n) (max n q)
  let chooseL (n q : ℕ) (S : Good) := (hExistsL n q S).choose
  have hL (n q : ℕ) (S : Good) := (hExistsL n q S).choose_spec
  let E := Good × ℕ
  let next (n : ℕ) (e : E) (S:=e.1.val) (L:=chooseL n e.2 e.1) :=
    category_anchor_advance hA hP hSymm hRow S.anchors S.good S.edges L
  let succ (n : ℕ) (e : E) : E :=
    let h := (next n e).choose_spec
    (⟨⟨(next n e).choose,e.1.val.live.mono h.2.2.1,h.1,h.2.1⟩,by
      intro x hx
      obtain ⟨a,ha,hd⟩ := h.2.2.2.1 x hx
      exact ((hL n e.2 e.1).2.1 a ha hd).2⟩,chooseL n e.2 e.1)
  obtain ⟨a,ha⟩ := (dense_of_mem_residual hA).inter_open_nonempty C oC nC
  let start : Good :=
    ⟨⟨{a},Finset.singleton_nonempty a,by simpa using ha.2,by simp⟩,by simpa using ha.1⟩
  let S : ℕ→E := Nat.rec (start,0) succ
  let L (n : ℕ) := chooseL n (S n).2 (S n).1
  have hNext (n : ℕ) : FiniteAnchorAdvance (S n).1.val.anchors (S (n+1)).1.val.anchors (L n) :=
    (next n (S n)).choose_spec.2.2
  have hLM (n : ℕ) : L n≤L (n+1) :=
    (le_max_right _ _).trans (hL (n+1) (S (n+1)).2 (S (n+1)).1).1
  let F : CantorFusion :=
    ⟨fun n=>(S n).1.val.anchors,(S 0).1.val.live,L,fun n=>(le_max_left _ _).trans (hL n _ _).1,
      fun n=>(hNext n).1,fun n=>(hNext n).2.1,fun n=>(hNext n).2.2⟩
  exact ⟨F,monotone_nat_of_le_succ hLM,fun n => (hL n _ _).2.1,fun n => (hL n _ _).2.2⟩

#print axioms category_anchor_advance
#print axioms category_anchor_fusion

end
end InvariantsUniversality.Chapter4.Eggleston
