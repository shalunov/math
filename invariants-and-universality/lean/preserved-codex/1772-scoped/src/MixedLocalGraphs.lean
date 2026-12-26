import IU1635Iteration
import MBV.Factors
import MBV.MatrixNames

/-! §17.7.2. Read the two outcomes of §16.3.5 in the graph-cover
language on the identical order. No order or iteration is chosen here. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
noncomputable section
universe u

namespace MixedBV
open Cardinal Order EastonGround EastonBV EastonBV.Name
open DeltaCount (Stage)

variable {P : Type u} [Preorder P] {ν : Cardinal.{u}}
local notation "B" => PosetRO P
local notation "V" => Stage (succ ν)
local notation "L" => ordLabel (Cardinal.ord (succ ν))

/-- Place a rectangular guest on two disjoint vertex sets. -/
private def tableGraph (G : V → Stage ν → B) : BooleanSimpleGraph B (V ⊕ Stage ν) where
  bit x y := match x, y with
    | .inl a, .inr b => G a b
    | .inr b, .inl a => G a b
    | _, _ => ⊥
  symm x y := by cases x <;> cases y <;> rfl
  loopless x := by cases x <;> rfl

/-- A single local graph embedding gives two families of total label
partitions. They read the two axes of the table on that same condition. -/
private theorem table_of_embedding (G : V → Stage ν → B)
    (e : (V ⊕ Stage ν) ≃ V) {H : BooleanSimpleGraph B V}
    {p : P} {Z : V → Name B}
    (h : LocalNamedEmbedding L p ((tableGraph G).relabel e.symm) H Z) :
    ∃ r t, condition p ≤ IU1635.represents P (succ ν) ν G (H.readGraph L) r t := by
  have : Nonempty V := mk_ne_zero_iff.mp
    ((mk_ord_toType (succ ν)).trans_ne (succ_ne_zero _))
  choose d hd using fun x : V => IU1632.Index.select
    (fun i => beq (Z x) (check (L i))) (image_cover (h.1 x))
  let a (x : V) := e (.inl x)
  let b (y : Stage ν) := e (.inr y)
  refine ⟨fun x => d (a x),fun y => d (b y),?_⟩
  apply le_iInf
  intro x
  apply le_iInf
  intro y
  apply le_iInf
  intro i
  apply le_iInf
  intro j
  apply le_himp_iff.mpr
  let c := condition p ⊓ ((d (a x)).piece i ⊓ (d (b y)).piece j)
  have hc : c ≤ condition p := inf_le_left
  have hi : c ≤ beq (Z (a x)) (check (L i)) :=
    (le_inf hc (inf_le_right.trans inf_le_left)).trans (hd (a x) i)
  have hj : c ≤ beq (Z (b y)) (check (L j)) :=
    (le_inf hc (inf_le_right.trans inf_le_right)).trans (hd (b y) j)
  have hs : c ⊓ G x y = c ⊓ mem (pair (Z (a x)) (Z (b y))) (H.readGraph L) := by
    have hxy := h.2.2 (a x) (b y)
    change condition p ⊓ (tableGraph G).bit (e.symm (e (.inl x))) (e.symm (e (.inr y))) =
      _ at hxy
    rw [e.symm_apply_apply,e.symm_apply_apply] at hxy
    simpa only [tableGraph,← inf_assoc,inf_eq_left.mpr hc] using congrArg (c ⊓ ·) hxy
  have he := hs.trans (graph_at_images (H := H) (ordLabel_inj _) hi hj)
  change c ≤ LockedRows.biimp (G x y) (checkedGraphRead (succ ν).ord (succ ν).ord (H.readGraph L) i j)
  rw [checkedGraphRead,BooleanSimpleGraph.readGraph,ground_graphMatrix_read _ (ordLabel_inj _)]
  exact le_inf (le_himp_iff.mpr (he.trans_le inf_le_right))
    (le_himp_iff.mpr (he.symm.trans_le inf_le_right))

theorem tables_lower (hn : ℵ₀ ≤ ν) (h : IU1635.Tables P (succ ν) (succ (succ ν)) ν)
    (J : Type u) (hj : #J < succ (succ ν)) (p : P) :
    ¬BelowBooleanCover L J p := by
  rintro ⟨H,hH⟩
  obtain ⟨j⟩ : Nonempty (Stage (#J) ≃ J) := Cardinal.eq.mp (mk_ord_toType _)
  obtain ⟨G,hG⟩ := h.2 (#J) hj (fun i => (H (j i)).readGraph L)
  have hsize : #(V ⊕ Stage ν) = #V := by
    rw [mk_sum,Cardinal.lift_id,Cardinal.lift_id]
    exact Cardinal.add_eq_left ((hn.trans (le_succ _)).trans_eq (mk_ord_toType _).symm)
      ((mk_ord_toType _).trans_le ((le_succ _).trans_eq (mk_ord_toType _).symm))
  obtain ⟨e⟩ := Cardinal.eq.mp hsize
  obtain ⟨q,_,k,Z,hZ⟩ := hH ((tableGraph G).relabel e.symm) p le_rfl
  obtain ⟨r,t,he⟩ := table_of_embedding G e hZ
  have hz := hG (j.symm k) r t
  rw [j.apply_symm_apply] at hz
  exact roSet_bot q ((condition_le_iff _ _).mp (he.trans_eq hz))

theorem universal_upper {H : BooleanSimpleGraph B V}
    (h : IU1635.Universal P (succ ν) H) (p : P) :
    BelowBooleanCover L PUnit.{u+1} p := by
  refine ⟨fun _ => H,fun G q _ => ?_⟩
  have hg := graph_actual (ordLabel_inj (succ ν).ord) G
  obtain ⟨F,he,hf⟩ := h (G.readGraph L) ⊤ hg.dom hg.symm hg.loopless
  obtain ⟨r,hr,Z,hZ⟩ := condition_choose (p := q) (le_top.trans hf)
  obtain ⟨hv,hi,hs⟩ := (localNamedEmbedding_iff_truth L r F H Z).mpr hZ
  refine ⟨r,hr,PUnit.unit,Z,hv,hi,fun x y => ?_⟩
  have heq := name_mem_context (D := condition r) (le_top.trans he)
    (pair (check (L x)) (check (L y)))
  rw [BooleanSimpleGraph.readGraph,BooleanSimpleGraph.readGraph,
    ground_graphMatrix_read _ (ordLabel_inj _),ground_graphMatrix_read _ (ordLabel_inj _)] at heq
  exact heq.trans (hs x y)

#print axioms tables_lower
#print axioms universal_upper
end MixedBV
end
