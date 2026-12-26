import MBV.BdDistance

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 400000
noncomputable section
universe u
namespace MixedBV.Wood
open Set Cardinal Ordinal Order EastonGround EastonBV EastonBV.Name SparseSpectrum
open scoped Classical
variable {P : Type u} [Preorder P] {ρ : Cardinal.{u}}
local notation "V" => DeltaCount.Stage ρ
local notation "B" => PosetRO P
local notation "L" => ordLabel ρ.ord

/-- A different strengthening and a different ground support may be
used at each vertex. Its support itself supplies the local slots. -/
theorem capped_local (l : Levels ρ) {H : BooleanSimpleGraph B V}
    (h : ∀ i (p : P), ∃ q ≤ p, #{j | condition q ⊓ H.bit i j ≠ ⊥} < ρ) :
    Capped l H := by
  apply (capped_iff l H).mpr
  intro i p
  obtain ⟨q,hq,small⟩ := h i p
  let U := {j | condition q ⊓ H.bit i j ≠ ⊥}
  obtain ⟨e⟩ := (Cardinal.eq (α := DeltaCount.Stage #U) (β := U)).mp (mk_ord_toType _)
  let slot (a : DeltaCount.Stage #U) (j : V) :=
    if (e a).val = j then condition q ⊓ H.bit i j else ⊥
  refine ⟨q,hq,#U,small,slot,?_,?_⟩
  · intro a y z ne
    by_cases eq : (e a).val = y
    · simp only [slot,ite_eq_right (eq.trans_ne ne)]
      exact disjoint_bot_right
    simp only [slot,ite_eq_right eq]
    exact disjoint_bot_left
  · intro j
    by_cases hj : condition q ⊓ H.bit i j = ⊥
    · exact hj.le.trans bot_le
    apply le_iSup_of_le (e.symm ⟨j,hj⟩)
    simp [slot]

/-- One valency-preserving map whose image distances are measured in
the whole host. -/
def Fits (G H : BooleanSimpleGraph B V) (f : V → V → B) : Prop :=
  ValMapAt ⊤ G H f ∧ ∀ x y i j n, f x i ⊓ f y j ⊓ nearBy G.bit n x y =
    f x i ⊓ f y j ⊓ nearBy H.bit n i j

/-- The same host name serves every context. The matrix witnessing the
map also witnesses every bound on the distance between a pair. -/
theorem single_cover {l : Levels ρ} {H : BooleanSimpleGraph B V}
    (cap : Capped l H) (ac : Acyclic H ⊤)
    (useH : ∀ G : BooleanSimpleGraph B V, Capped l G → Acyclic G ⊤ → ∃ f, Fits G H f) :
    ∀ d : B, Cover l (ULift.{u} Unit) d := by
  intro d
  let Y := H.readGraph L
  refine ⟨fun _ => Y,fun _ => (read_forest cap ac).shrink le_top,?_⟩
  intro c X hX p _ hp
  obtain ⟨G,hG,aG,eq⟩ := hX.normal
  obtain ⟨f,val,dist⟩ := useH G hG aG
  have gx (x y : V) : condition p ⊓ G.bit x y =
      condition p ⊓ mem (pair (check (L x)) (check (L y))) X := by
    rw [eq,← inf_assoc,inf_eq_left.mpr hp]
  have hy (i j : V) : condition p ⊓ H.bit i j =
      condition p ⊓ mem (pair (check (L i)) (check (L j))) Y := by
    unfold Y
    rw [BooleanSimpleGraph.readGraph,ground_graphMatrix_read L (ordLabel_inj _)]
  refine ⟨p,le_rfl,⟨()⟩,graphMatrix L f,
    (val.shrink le_top).to_embedding (ordLabel_inj _) gx hy,?_⟩
  intro x y i j n
  dsimp only
  rw [assignedPairRead,assignedPairRead,ground_graphMatrix_read L (ordLabel_inj _),
    ground_graphMatrix_read L (ordLabel_inj _)]
  let a := condition p ⊓ f x i ⊓ f y j
  have le : a ≤ condition p := inf_le_left.trans inf_le_left
  have image : a ≤ f x i ⊓ f y j := inf_le_inf inf_le_right le_rfl
  have guest : condition p ⊓ nearBy G.bit n x y = condition p ⊓ near X n x y :=
    nearBy_congr (T := fun u v : V => mem (pair (check (L u)) (check (L v))) X) gx n x y
  have host : condition p ⊓ nearBy H.bit n i j = condition p ⊓ near Y n i j :=
    nearBy_congr (T := fun u v : V => mem (pair (check (L u)) (check (L v))) Y) hy n i j
  exact (Plain.subcontext le guest).symm.trans
    ((Plain.subcontext image (dist x y i j n)).trans (Plain.subcontext le host))

#check single_cover
#check capped_local
#print axioms Fits
#print axioms capped_local
#print axioms single_cover
end MixedBV.Wood
end
