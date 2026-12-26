import IU1635Iteration

/-! §16.3.6. The induced graph in the whole Boolean completion gives a
single binary table on the same checked roster. The two label functions
are genuine partition names, chosen jointly across the entire table. -/
noncomputable section
universe u
namespace IU.Model1636
open Cardinal EastonGround EastonBV EastonBV.Name
open DeltaCount (Stage)

variable {P V : Type u} [Preorder P] {Λ : Cardinal.{u}}
local notation "𝔹" => PosetRO P

private theorem pair_membership {A x x' y y' : Name 𝔹} {c : 𝔹}
    (hx : c ≤ beq x x') (hy : c ≤ beq y y') :
    c ⊓ mem (pair x y) A = c ⊓ mem (pair x' y') A := by
  have h := pair_congr hx hy
  apply le_antisymm
  · exact le_inf inf_le_left ((inf_le_inf_right _ h).trans (mem_congr_item _ _ _))
  · rw [beq_symm] at h
    exact le_inf inf_le_left ((inf_le_inf_right _ h).trans (mem_congr_item _ _ _))

private theorem matrix_domain (l : V → PSet.{u}) (F : BooleanSimpleGraph 𝔹 V) :
    ⊤ ≤ sub (F.readGraph l) (check (groundPairs l)) := by
  apply le_iInf
  intro z
  change V × V at z
  apply le_himp_iff.mpr
  change ⊤ ⊓ F.bit z.1 z.2 ≤ mem (pair (check (l z.1)) (check (l z.2)))
    (check (groundPairs l))
  rw [← check_groundPair]
  exact le_top.trans (entry_mem (check (groundPairs l) : Name 𝔹) z)

/-- At full truth the graph returned by the W-name formulation has
exactly the original bits, including the negative instances. -/
private theorem universal_on_matrix {H : BooleanSimpleGraph 𝔹 (Stage Λ)}
    (hu : IU1635.Universal P Λ H) (F : BooleanSimpleGraph 𝔹 (Stage Λ)) :
    ⊤ ≤ ⨆ Z, namedEmbeddingValue (ordLabel Λ.ord) F H Z := by
  let l := ordLabel Λ.ord
  have rd (G : BooleanSimpleGraph 𝔹 (Stage Λ)) (x y) :
      checkedGraphRead Λ.ord Λ.ord (G.readGraph l) x y = G.bit x y :=
    ground_graphMatrix_read l (ordLabel_inj _) G.bit x y
  obtain ⟨G,he,hG⟩ := hu (F.readGraph l) ⊤ (matrix_domain l F)
    (fun x y => by rw [rd,rd,F.symm]) (fun x => by rw [rd,F.loopless,top_inf_eq])
  rw [beq_iff] at he
  have eq (x y : Stage Λ) : F.bit x y = G.bit x y := by
    rw [← rd F, ← rd G]
    exact le_antisymm
      ((top_inf_eq _).symm.le.trans (mem_congr_set (he.trans inf_le_left)))
      ((top_inf_eq _).symm.le.trans (mem_congr_set (he.trans inf_le_right)))
  have same : F.bit = G.bit := funext fun x => funext (eq x)
  unfold namedEmbeddingValue
  rw [same]
  exact hG

/-- Mix an entire assignment on a common partition before reading any
particular pair. This retains the correlation of the two images. -/
private theorem embedding_labels [Nonempty V] (l : V → PSet.{u})
    (hl : ∀ i j, PSet.Equiv (l i) (l j) → i = j)
    (F H : BooleanSimpleGraph 𝔹 V)
    (hu : ⊤ ≤ ⨆ Z, namedEmbeddingValue l F H Z) :
    ∃ f : V → IU1632.Index 𝔹 V, ∀ x y i j,
      (f x).piece i ⊓ (f y).piece j ⊓ H.bit i j =
      (f x).piece i ⊓ (f y).piece j ⊓ F.bit x y := by
  have : Nonempty (V → Name 𝔹) := ⟨fun _ => empty⟩
  obtain ⟨I,a,Z,hZ⟩ := IU1632.Raw.choosePieces (namedEmbeddingValue l F H) hu
  have h (k) : a.piece k ≤ namedEmbeddingValue l F H (Z k) := by
    simpa only [top_inf_eq] using hZ k
  let w (x : V) := mix a.piece (fun k => Z k x)
  have hw (k x) : a.piece k ≤ beq (w x) (Z k x) :=
    mix_at a.piece (fun i => Z i x) (fun _ _ e => a.apart e) k
  have hm (x) : ⊤ ≤ mem (w x) (check (ProofRoster V l)) := by
    rw [← a.total]
    apply iSup_le
    intro k
    have hmem : a.piece k ≤ mem (Z k x) (check (ProofRoster V l)) :=
      (((h k).trans inf_le_left).trans inf_le_left).trans (iInf_le _ x)
    exact (le_inf ((hw k x).trans_eq (beq_symm _ _)) hmem).trans (mem_congr_item _ _ _)
  have value (x y) : mem (pair (w x) (w y)) (H.readGraph l) = F.bit x y := by
    have point (k : I) : a.piece k ⊓ mem (pair (w x) (w y)) (H.readGraph l) =
        a.piece k ⊓ F.bit x y := by
      rw [pair_membership (hw k x) (hw k y)]
      have hs := (((h k).trans inf_le_right).trans (iInf_le _ x)).trans (iInf_le _ y)
      exact le_antisymm (le_inf inf_le_left (le_himp_iff.mp (hs.trans inf_le_right)))
        (le_inf inf_le_left (le_himp_iff.mp (hs.trans inf_le_left)))
    have e := iSup_congr point
    simpa only [← iSup_inf_eq, a.total, top_inf_eq] using e
  have labels (x) : ∃ r : IU1632.Index 𝔹 V, ∀ i, r.piece i ≤ beq (w x) (check (l i)) := by
    have cover : ⊤ ≤ ⨆ i, beq (w x) (check (l i)) := by
      simpa only [ProofRoster, check, mem, idx, weight, item, top_inf_eq] using hm x
    obtain ⟨r,hr⟩ := IU1632.Index.select _ cover
    exact ⟨r,fun i => by simpa only [top_inf_eq] using hr i⟩
  choose f hf using labels
  refine ⟨f,fun x y i j => ?_⟩
  let c := (f x).piece i ⊓ (f y).piece j
  have hx : c ≤ beq (w x) (check (l i)) := inf_le_left.trans (hf x i)
  have hy : c ≤ beq (w y) (check (l j)) := inf_le_right.trans (hf y j)
  rw [← value x y, pair_membership hx hy, BooleanSimpleGraph.readGraph,
    ground_graphMatrix_read _ hl]

private def bipartiteName (T : V → V → 𝔹) : BooleanSimpleGraph 𝔹 (V ⊕ V) where
  bit x y := match x,y with
    | .inl i, .inr j => T i j
    | .inr j, .inl i => T i j
    | _,_ => ⊥
  symm x y := by cases x <;> cases y <;> rfl
  loopless x := by cases x <;> rfl

/-- Pass from the actual universal graph of §16.3.5(b) to a binary
table accepting arbitrary Boolean matrices on the two axes. -/
theorem graph_to_named_table (hΛ : ℵ₀ ≤ Λ) {H : BooleanSimpleGraph 𝔹 (Stage Λ)}
    (hu : IU1635.Universal P Λ H) (T : Stage Λ → Stage Λ → 𝔹) :
    ∃ f g : Stage Λ → IU1635.Label P Λ, ∀ x y i j,
      (f x).piece i ⊓ (g y).piece j ⊓ H.bit i j =
      (f x).piece i ⊓ (g y).piece j ⊓ T x y := by
  have : Infinite (Stage Λ) := Cardinal.aleph0_le_mk_iff.mp (hΛ.trans_eq (mk_ord_toType _).symm)
  have size : #(Stage Λ ⊕ Stage Λ) = #(Stage Λ) := by
    rw [mk_sum, lift_id, add_eq_self (aleph0_le_mk _)]
  obtain ⟨e⟩ := Cardinal.eq.mp size
  let F := (bipartiteName T).relabel e.symm
  obtain ⟨r,hr⟩ := embedding_labels (ordLabel Λ.ord) (ordLabel_inj _) F H
    (universal_on_matrix hu F)
  refine ⟨fun x => r (e (.inl x)),fun y => r (e (.inr y)),fun x y i j => ?_⟩
  have cross : F.bit (e (.inl x)) (e (.inr y)) = T x y := by
    change (bipartiteName T).bit (e.symm (e (.inl x))) (e.symm (e (.inr y))) = _
    rw [e.symm_apply_apply,e.symm_apply_apply]
    rfl
  rw [← cross]
  exact hr _ _ _ _

#print axioms graph_to_named_table
end IU.Model1636
