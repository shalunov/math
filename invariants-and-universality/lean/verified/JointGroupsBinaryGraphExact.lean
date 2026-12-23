module
public import JointGroupsTableLowerExact
public import InvariantsAndUniversality.Universality.RootValency.GraphCode

@[expose] public section
open scoped Cardinal Classical
universe u
namespace IU.Root.Ch17.JointGroups
noncomputable section

abbrev BTable (b : Cardinal.{u}) := TableCode (ULift.{u} Bool) b

def tableBipartite {b : Cardinal.{u}} (T : BTable b) : SimpleGraph (T.rows ⊕ T.cols) where
  Adj := fun x y => match x, y with
    | .inl i, .inr j => (T.val i j).down = true
    | .inr j, .inl i => (T.val i j).down = true
    | _, _ => False
  symm := ⟨by intro x y h; cases x <;> cases y <;> exact h⟩
  loopless := ⟨by intro x; cases x <;> exact not_false⟩

theorem tableBipartite_card {b : Cardinal.{u}} (hb : ℵ₀ ≤ b) (T : BTable b) :
    Cardinal.mk (T.rows ⊕ T.cols) ≤ b := by
  rw [Cardinal.mk_sum,Cardinal.lift_id,Cardinal.lift_id]
  have h := Cardinal.mk_ord_toType b
  exact (add_le_add ((Cardinal.mk_subtype_le _).trans_eq h)
    ((Cardinal.mk_subtype_le _).trans_eq h)).trans_eq (Cardinal.add_eq_self hb)

def tableGraph {b : Cardinal.{u}} (hb : ℵ₀ ≤ b) (T : BTable b) : GraphCode b :=
  GraphCode.ofGraph (tableBipartite T) (tableBipartite_card hb T)

def graphTable {b : Cardinal.{u}} (G : GraphCode b) : BTable b :=
  let f : G.verts ↪ b.ord.ToType := Classical.choice ((Cardinal.le_def _ _).mp
    ((Cardinal.mk_subtype_le G.verts).trans_eq ((Cardinal.mk_out b).trans (Cardinal.mk_ord_toType b).symm)))
  let e := Equiv.ofInjective f f.injective
  ⟨Set.range f,Set.range f,fun x y => ⟨decide (G.graph.Adj (e.symm x) (e.symm y))⟩⟩

theorem tableGraph_to_graphTable {a b : Cardinal.{u}} (ha : ℵ₀ ≤ a) (T : BTable a) (G : GraphCode b) :
    Nonempty ((tableGraph ha T).graph ↪g G.graph) → TableReceives T (graphTable G) := by
  rintro ⟨g⟩
  unfold graphTable
  dsimp only
  let f : G.verts ↪ b.ord.ToType := Classical.choice ((Cardinal.le_def _ _).mp
    ((Cardinal.mk_subtype_le G.verts).trans_eq ((Cardinal.mk_out b).trans (Cardinal.mk_ord_toType b).symm)))
  let e := Equiv.ofInjective f f.injective
  let j := (g.comp (GraphCode.normalIso (tableBipartite T) (tableBipartite_card ha T)).toEmbedding)
  let L : T.rows ↪ T.rows ⊕ T.cols := ⟨Sum.inl,Sum.inl_injective⟩
  let R : T.cols ↪ T.rows ⊕ T.cols := ⟨Sum.inr,Sum.inr_injective⟩
  refine ⟨L.trans (j.toEmbedding.trans e.toEmbedding),R.trans (j.toEmbedding.trans e.toEmbedding),?_⟩
  intro x y
  apply ULift.ext
  change decide (G.graph.Adj (e.symm (e (j (L x)))) (e.symm (e (j (R y))))) = (T.val x y).down
  rw [e.symm_apply_apply,e.symm_apply_apply]
  have h : G.graph.Adj (j (L x)) (j (R y)) ↔ (T.val x y).down = true := j.map_rel_iff
  cases hBit : (T.val x y).down <;> simp [h,hBit]

def tablePairs {b : Cardinal.{u}} (T : BTable b) : SimpleGraph (T.rows × T.cols) where
  Adj x y := x ≠ y ∧ (T.val x.1 y.2).down = true ∧ (T.val y.1 x.2).down = true
  symm := ⟨fun _ _ h => ⟨h.1.symm,h.2.2,h.2.1⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

theorem tablePairs_card {b : Cardinal.{u}} (hb : ℵ₀ ≤ b) (T : BTable b) :
    Cardinal.mk (T.rows × T.cols) ≤ b := by
  rw [Cardinal.mk_prod,Cardinal.lift_id,Cardinal.lift_id]
  have h := Cardinal.mk_ord_toType b
  exact (mul_le_mul' ((Cardinal.mk_subtype_le _).trans_eq h)
    ((Cardinal.mk_subtype_le _).trans_eq h)).trans_eq (Cardinal.mul_eq_self hb)

def pairGraph {b : Cardinal.{u}} (hb : ℵ₀ ≤ b) (T : BTable b) : GraphCode b :=
  GraphCode.ofGraph (tablePairs T) (tablePairs_card hb T)

theorem graphTable_to_pairGraph {a b : Cardinal.{u}} (hb : ℵ₀ ≤ b) (G : GraphCode a) (T : BTable b) :
    TableReceives (graphTable G) T → Nonempty (G.graph ↪g (pairGraph hb T).graph) := by
  unfold graphTable
  dsimp only
  let f : G.verts ↪ a.ord.ToType := Classical.choice ((Cardinal.le_def _ _).mp
    ((Cardinal.mk_subtype_le G.verts).trans_eq ((Cardinal.mk_out a).trans (Cardinal.mk_ord_toType a).symm)))
  let e := Equiv.ofInjective f f.injective
  rintro ⟨l,r,h⟩
  let g : G.graph ↪g tablePairs T := {
    toFun := fun x => (l (e x),r (e x))
    inj' := fun _ _ hh => e.injective (l.injective (congrArg Prod.fst hh))
    map_rel_iff' := by
      intro x y
      have eq (x y : G.verts) :
          (T.val (l (e x)) (r (e y))).down = decide (G.graph.Adj x y) := by
        have he := congrArg ULift.down (h (e x) (e y))
        change (T.val (l (e x)) (r (e y))).down =
          decide (G.graph.Adj (e.symm (e x)) (e.symm (e y))) at he
        simpa only [e.symm_apply_apply] using he
      change _ ≠ _ ∧ (T.val (l (e x)) (r (e y))).down = true ∧
        (T.val (l (e y)) (r (e x))).down = true ↔ G.graph.Adj x y
      rw [eq,eq,decide_eq_true_eq,decide_eq_true_eq]
      exact ⟨fun hh => hh.2.1,fun hh => ⟨fun he => hh.ne (e.injective (l.injective (congrArg Prod.fst he))),
        hh,hh.symm⟩⟩ }
  exact ⟨(GraphCode.normalIso (tablePairs T) (tablePairs_card hb T)).toEmbedding.comp g⟩

theorem binary_graph_joint_equiv {I : Type u} (J : ExceptionIdeal I)
    {a b : I → Cardinal.{u}} (ha : ∀ i, ℵ₀ ≤ a i) (hb : ∀ i, ℵ₀ ≤ b i)
    (q : Cardinal.{u}) :
    TableCover J (fun _ => ULift.{u} Bool) a b q ↔
      JointCover J (fun i (G : GraphCode (a i)) (H : GraphCode (b i)) => Nonempty (G.graph ↪g H.graph)) q := by
  exact ⟨joint_cover_of_coding J (fun _ G => graphTable G) (fun i T => pairGraph (hb i) T)
    (fun i G T => graphTable_to_pairGraph (hb i) G T) q,
    joint_cover_of_coding J (fun i T => tableGraph (ha i) T) (fun _ G => graphTable G)
    (fun i T G => tableGraph_to_graphTable (ha i) T G) q⟩

#print axioms binary_graph_joint_equiv
end
end IU.Root.Ch17.JointGroups
