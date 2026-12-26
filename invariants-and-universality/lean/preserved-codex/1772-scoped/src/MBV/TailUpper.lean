import MBV.TailFrame

/-! One table codes the entire tuple, with one common refinement. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 1500000
noncomputable section
universe u
namespace MixedBV
open Set Cardinal Ordinal Order EastonGround EastonBV EastonBV.Name SparseSpectrum
variable {P V I : Type u} [Preorder P]
local notation "B" => PosetRO P
local notation "N" => Name B

/-- First forget the edges. On the edgeless rosters the reverse matches
are empty, so the existing name reader gives the injection matrix.
Restore the actual comparisons from the original embedding relation. -/
theorem map_of_embedding {L : V → PSet.{u}} {c : B} {X Y E : N}
    {G H : BooleanSimpleGraph B V}
    (hl : ∀ x y, PSet.Equiv (L x) (L y) → x = y)
    (hX : ∀ x y, c ⊓ G.bit x y = c ⊓ mem (pair (check (L x)) (check (L y))) X)
    (hY : ∀ x y, c ⊓ H.bit x y = c ⊓ mem (pair (check (L x)) (check (L y))) Y)
    (h : EmbeddingAt L c X Y E) : ∃ f, MapAt c G H f := by
  let A : BooleanSimpleGraph B V := ⟨fun _ _ => ⊥,fun _ _ => rfl,fun _ => rfl⟩
  have ha (x y : V) : c ⊓ A.bit x y =
      c ⊓ mem (pair (check (L x)) (check (L y))) empty := by
    rw [mem_empty_read]
  have h0 : ValEmbeddingAt L c empty empty E := by
    refine ⟨⟨h.dom,h.total,h.fibre,h.injective,?_⟩,?_⟩
    · intro x y z w
      simp only [mem_empty_read]
    · intro x v
      refine ⟨empty,?_,?_,?_,?_,?_⟩
      · exact le_iInf fun i : PEmpty => PEmpty.elim i
      all_goals simp only [assignedPairRead,mem_empty_read,inf_bot_eq,bot_le,implies_true]
  have hf := (ValEmbeddingAt.to_map_on hl ha ha h0).1
  refine ⟨_,hf.total,hf.unique,hf.inj,?_⟩
  intro x y i j
  let d := c ⊓ assignedPairRead L E x (check (L i)) ⊓ assignedPairRead L E y (check (L j))
  have hd : d ≤ c := inf_le_left.trans inf_le_left
  have cut {u v : B} (he : c ⊓ u = c ⊓ v) : d ⊓ u = d ⊓ v := by
    simpa only [← inf_assoc,inf_eq_left.mpr hd] using congrArg (d ⊓ ·) he
  exact (cut (hX x y)).trans ((h.signs x y (check (L i)) (check (L j))).trans (cut (hY i j)).symm)

private theorem tuple_identity {L : V → PSet.{u}} {c : B} {G H : BooleanSimpleGraph B V}
    (hl : ∀ x y, PSet.Equiv (L x) (L y) → x = y)
    (he : ∀ x y, c ⊓ G.bit x y = c ⊓ H.bit x y) :
    MapAt c G H (fun x i => beq (check (L x)) (check (L i))) := by
  refine to_map hl (z := fun x => check (L x)) ?_ ?_ ?_
  · intro x
    rw [roster_at]
    exact le_iSup_of_le x (by rw [beq_refl]; exact le_top)
  · intro x y ne
    rw [check_beq,ite_eq_right (fun e => ne (hl x y e)),compl_bot]
    exact le_top
  · intro x y
    rw [BooleanSimpleGraph.readGraph,ground_graphMatrix_read L hl,he]

#check map_of_embedding
#print axioms map_of_embedding
#print axioms tuple_identity

/-- Use a single bank lookup on the disjoint union of all adjacency
tables. Symmetrization and deletion of the diagonal make every decoded
host a graph everywhere. On the common piece each identity map works. -/
theorem tuple_upper {ρ t : Cardinal.{u}} (hr : ℵ₀ ≤ ρ) (hI : #I ≤ ρ)
    (b : I → Cardinal.{u}) (ht : ∀ i, b i ≤ ρ) (bank : Bank P ρ t) :
    ∃ J : Type u, #J ≤ t ∧ TupleCover P J b ⊤ := by
  classical
  let W (i : I) := DeltaCount.Stage (b i)
  let A := Σ i : I, W i × W i
  have square : ρ * ρ = ρ := (mul_eq_max hr hr).trans (max_self ρ)
  have small (i : I) : #(W i × W i) ≤ ρ := by
    have hi : #(W i) ≤ ρ := (mk_ord_toType _).trans_le (ht i)
    rw [mk_prod,Cardinal.lift_id]
    exact (mul_le_mul' hi hi).trans_eq square
  have size : #A ≤ ρ := by
    unfold A
    rw [mk_sigma]
    exact (Cardinal.sum_le_mk_mul_iSup _).trans ((mul_le_mul' hI (ciSup_le' small)).trans_eq square)
  obtain ⟨e⟩ := (Cardinal.le_def A (DeltaCount.Stage ρ)).mp (size.trans_eq (mk_ord_toType _).symm)
  obtain ⟨T,hT,cover⟩ := bank
  let read (j : T) (i : I) (x y : W i) := j.val (e ⟨i,x,y⟩)
  let H (j : T) (i : I) : BooleanSimpleGraph B (W i) := by
    refine ⟨fun x y => if x = y then ⊥ else read j i x y ⊓ read j i y x,?_,?_⟩
    · intro x y
      rcases eq_or_ne x y with rfl | hn
      · rfl
      rw [ite_eq_right hn,ite_eq_right hn.symm,inf_comm]
    · intro x
      exact ite_eq_left rfl
  let L (i : I) := ordLabel (b i).ord
  refine ⟨T,hT,fun j i => (H j i).readGraph (L i),
    fun j i => graph_actual (ordLabel_inj _) _,?_⟩
  intro c U hU p _ hp
  choose G hG using fun i => receiver_matrix (ρ := b i) (U i)
  let source (a : A) := (G a.1).bit a.2.1 a.2.2
  obtain ⟨q,hq,g,hg,eq⟩ := cover (Function.extend e source (fun _ => ⊥)) p
  let j : T := ⟨g,hg⟩
  refine ⟨q,hq,j,fun i => graphMatrix (L i) (fun x y => beq (check (L i x)) (check (L i y))),?_⟩
  intro i
  have hread (x y : W i) : condition q ⊓ (G i).bit x y = condition q ⊓ read j i x y := by
    have h := eq (e ⟨i,x,y⟩)
    rw [e.injective.extend_apply] at h
    exact h
  have he (x y : W i) : condition q ⊓ (G i).bit x y = condition q ⊓ (H j i).bit x y := by
    change _ = condition q ⊓ (if x = y then ⊥ else read j i x y ⊓ read j i y x)
    by_cases h : x = y
    · subst y
      rw [ite_eq_left rfl,(G i).loopless]
    rw [ite_eq_right h,← inf_assoc,← hread,inf_right_comm,← hread,(G i).symm y x,inf_assoc,inf_idem]
  apply (tuple_identity (ordLabel_inj _) he).to_embedding (ordLabel_inj _)
  · intro x y
    have hqc := (condition_mono hq).trans hp
    simpa only [← inf_assoc,inf_eq_left.mpr hqc] using
      congrArg (condition q ⊓ ·) (hG i c (hU i) x y)
  · intro x y
    change condition q ⊓ (H j i).bit x y = condition q ⊓
      mem (pair (check (L i x)) (check (L i y))) ((H j i).readGraph (L i))
    rw [BooleanSimpleGraph.readGraph,ground_graphMatrix_read (L i) (ordLabel_inj _)]

#check tuple_upper
#print axioms tuple_upper
end MixedBV
end
