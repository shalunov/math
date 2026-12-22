module
public import SplitCompleteWitness
public import Mathlib.SetTheory.Cardinal.Regular

@[expose] public section
open scoped Cardinal Ordinal
universe u
namespace IU.Root.BlockIncidence.InternalSparse.SparseConnector
open SimpleGraph SimpleGraph.Walk

variable {U V J : Type u}

/-- If an edge is the unique way out of a set, it is an actual bridge. -/
theorem bridge_of_unique_cut {G : SimpleGraph V} {a b : V} (P : V → Prop)
    (ha : P a) (hb : ¬P b)
    (h : ∀ ⦃x y : V⦄, G.Adj x y → P x → ¬P y → s(x,y) = s(a,b)) : G.IsBridge s(a,b) := by
  apply isBridge_iff.mpr
  rintro ⟨p⟩
  have keep {x y : V} (w : (G.deleteEdges {s(a,b)}).Walk x y) : P x → P y := by
    induction w with
    | nil => exact id
    | @cons x z y hadj p ih =>
      intro hx
      apply ih
      by_contra hz
      obtain ⟨hedge,hmem⟩ := deleteEdges_adj.mp hadj
      exact hmem (Set.mem_singleton_iff.mpr (h hedge hx hz))
  exact hb (keep p ha)

section Crown
variable (L : J → Type u)

abbrev Leaves := Σ j : J,L j
abbrev Crown := Option (J ⊕ Leaves L)
def crownRoot : Crown L := none
def crownCentre (j : J) : Crown L := some (.inl j)
def crownLeaf (x : Leaves L) : Crown L := some (.inr x)

def crownAdj : Crown L → Crown L → Prop
  | none, some (.inl _) | some (.inl _), none => True
  | some (.inl i), some (.inr v) | some (.inr v), some (.inl i) => i = v.1
  | _,_ => False

def crown : SimpleGraph (Crown L) where
  Adj := crownAdj L
  symm.symm := by rintro (_|(i|l)) (_|(j|m)) h <;> exact h
  loopless.irrefl := by rintro (_|(i|l)) h <;> exact h

theorem crown_rootCentre (j : J) : (crown L).Adj (crownRoot L) (crownCentre L j) := trivial

theorem crown_centreLeaf (l : Leaves L) : (crown L).Adj (crownCentre L l.1) (crownLeaf L l) := rfl

theorem crown_connected : (crown L).Connected := by
  apply (connected_iff_exists_forall_reachable (crown L)).mpr
  refine ⟨crownRoot L,?_⟩
  rintro (_|(j|l))
  · exact Reachable.refl _
  · exact (crown_rootCentre L j).reachable
  · exact (crown_rootCentre L l.1).reachable.trans (crown_centreLeaf L l).reachable

def crownBranch : Crown L → Option J
  | none => none
  | some (.inl j) => some j
  | some (.inr l) => some l.1

theorem crown_rootCentre_bridge (j : J) :
    (crown L).IsBridge s(crownRoot L,crownCentre L j) := by
  apply bridge_of_unique_cut (fun p => crownBranch L p ≠ some j) (by simp [crownBranch,crownRoot])
    (by simp [crownBranch,crownCentre])
  rintro (_|(i|l)) (_|(k|m)) h he hf <;> try exact h.elim
  · have hk : k = j := by simpa [crownBranch] using hf
    subst k
    rfl
  · simp [crownBranch] at hf
  · change i = m.1 at h
    have hh : m.1 = j := by simpa [crownBranch] using hf
    exact (he (congrArg some (h.trans hh))).elim
  · change k = l.1 at h
    have hh : k = j := by simpa [crownBranch] using hf
    exact (he (congrArg some (h.symm.trans hh))).elim

theorem crown_centreLeaf_bridge (l : Leaves L) :
    (crown L).IsBridge s(crownCentre L l.1,crownLeaf L l) := by
  apply bridge_of_unique_cut (· ≠ crownLeaf L l) (by simp [crownCentre,crownLeaf]) (by simp)
  intro x y he hx hy
  have hy' : y = crownLeaf L l := not_not.mp hy
  subst y
  rcases x with (_|(i|x))
  · exact he.elim
  · change i = l.1 at he
    subst i
    rfl
  · exact he.elim

theorem crown_edge_bridge {x y : Crown L} (h : (crown L).Adj x y) :
    (crown L).IsBridge s(x,y) := by
  rcases x with (_|(i|l)) <;> rcases y with (_|(j|m)) <;> try exact h.elim
  · exact crown_rootCentre_bridge L j
  · rw [Sym2.eq_swap]
    exact crown_rootCentre_bridge L i
  · change i = m.1 at h
    subst i
    exact crown_centreLeaf_bridge L m
  · change j = l.1 at h
    subst j
    rw [Sym2.eq_swap]
    exact crown_centreLeaf_bridge L l

theorem crown_cycleFree : CycleFree (crown L) := by
  intro v p hp
  exact (crown_edge_bridge L (p.adj_snd hp.not_nil)).notMem_edges_of_isCycle hp
    (mk_start_snd_mem_edges hp.not_nil)


def rootRead : (crown L).neighborSet (crownRoot L) → J
  | ⟨.some (.inl j),_⟩ => j
  | ⟨.none,h⟩ | ⟨.some (.inr _),h⟩ => h.elim

theorem rootRead_spec (p : (crown L).neighborSet (crownRoot L)) :
    p.val = crownCentre L (rootRead L p) := by
  rcases p with ⟨(_|(i|v)),h⟩
  · exact h.elim
  · rfl
  · exact h.elim

def root_neighbors : (crown L).neighborSet (crownRoot L) ↪ J where
  toFun := rootRead L
  inj' p q h := Subtype.ext ((rootRead_spec L p).trans ((congrArg (crownCentre L) h).trans (rootRead_spec L q).symm))

def centreRead (j : J) : (crown L).neighborSet (crownCentre L j) → Option (L j)
  | ⟨.none,_⟩ => none
  | ⟨.some (.inr ⟨i,l⟩),h⟩ => some (cast (congrArg L (show j = i from h).symm) l)
  | ⟨.some (.inl _),h⟩ => h.elim

def centreRebuild (j : J) : Option (L j) → Crown L
  | none => crownRoot L
  | some l => crownLeaf L ⟨j,l⟩

theorem centreRead_spec (j : J) (p : (crown L).neighborSet (crownCentre L j)) :
    p.val = centreRebuild L j (centreRead L j p) := by
  rcases p with ⟨(_|(i|⟨i,l⟩)),h⟩
  · rfl
  · exact h.elim
  · change j = i at h
    subst i
    rfl

def centre_neighbors (j : J) : (crown L).neighborSet (crownCentre L j) ↪ Option (L j) where
  toFun := centreRead L j
  inj' p q h := Subtype.ext ((centreRead_spec L j p).trans
    ((congrArg (centreRebuild L j) h).trans (centreRead_spec L j q).symm))

theorem leaf_neighbor_eq_centre (l : Leaves L) (p : (crown L).neighborSet (crownLeaf L l)) :
    p.val = crownCentre L l.1 := by
  rcases p with ⟨(_|(i|x)),h⟩
  · exact h.elim
  · change i = l.1 at h
    exact congrArg (crownCentre L) h
  · exact h.elim

theorem leaf_neighbors_subsingleton (l : Leaves L) :
    Subsingleton ((crown L).neighborSet (crownLeaf L l)) :=
  ⟨fun p q => Subtype.ext ((leaf_neighbor_eq_centre L l p).trans (leaf_neighbor_eq_centre L l q).symm)⟩

theorem crown_strict_cap {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ)
    (hJ : Cardinal.mk J < κ) (hL : ∀ j, Cardinal.mk (L j) < κ) :
    ∀ x, valency (crown L) x < κ := by
  rintro (_|(j|l))
  · exact (Cardinal.mk_le_of_injective (root_neighbors L).injective).trans_lt hJ
  · have h := Cardinal.mk_le_of_injective (centre_neighbors L j).injective
    rw [Cardinal.mk_option] at h
    exact h.trans_lt (Cardinal.add_one_lt_of_lt hκ (hL j))
  · have h : Cardinal.mk ((crown L).neighborSet (crownLeaf L l)) ≤ 1 :=
      Cardinal.mk_le_one_iff_set_subsingleton.mpr (fun x hx y hy => congrArg Subtype.val
        ((leaf_neighbors_subsingleton L l).allEq ⟨x,hx⟩ ⟨y,hy⟩))
    exact h.trans_lt (Cardinal.one_lt_aleph0.trans_le hκ)

theorem crown_size {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ)
    (hJ : Cardinal.mk J ≤ κ) (hLeaves : Cardinal.mk (Leaves L) = κ) :
    Cardinal.mk (Crown L) = κ := by
  rw [Cardinal.mk_option,Cardinal.mk_sum,Cardinal.lift_id,Cardinal.lift_id,hLeaves,
    Cardinal.add_eq_max' hκ,max_eq_right hJ,Cardinal.add_one_eq hκ]

def leafEmbedding : Leaves L ↪ Crown L where
  toFun := crownLeaf L
  inj' := fun _ _ h => Sum.inr.inj (Option.some.inj h)

end Crown

theorem singular_leaf_bank {κ : Cardinal.{u}} (hκ : κ.IsSingular) :
    ∃ (J : Type u) (L : J → Type u),
      Cardinal.mk J < κ ∧ (∀ j, Cardinal.mk (L j) < κ) ∧ Cardinal.mk (Leaves L) = κ := by
  obtain ⟨s,hs,hsize⟩ := Order.exists_cof_eq κ.ord.ToType
  let L (j : s) : Type u := Set.Iic j.val
  have hbase : Cardinal.mk κ.ord.ToType = κ := by rw [Cardinal.mk_toType,Cardinal.card_ord]
  have hs' : Cardinal.mk s < κ := by
    rw [hsize,Ordinal.cof_toType]
    exact hκ.cof_ord_lt
  have hL (j : s) : Cardinal.mk (L j) < κ := by
    rw [← hbase]
    exact Cardinal.mk_Iic_lt j.val (by rw [hbase,Ordinal.type_toType]) (hbase.symm ▸ hκ.aleph0_le)
  refine ⟨s,L,hs',hL,le_antisymm ?_ ?_⟩
  · rw [Cardinal.mk_sigma]
    exact (Cardinal.sum_le_sum _ _ (fun j => (hL j).le)).trans
      (by rw [Cardinal.sum_const']; exact (mul_le_mul' hs'.le le_rfl).trans_eq (Cardinal.mul_eq_self hκ.aleph0_le))
  · have honto : Function.Surjective (fun p : Leaves L => p.2.val) := by
      intro x
      obtain ⟨j,hj,hx⟩ := hs x
      exact ⟨⟨⟨j,hj⟩,⟨x,hx⟩⟩,rfl⟩
    exact hbase.symm.le.trans (Cardinal.mk_le_of_surjective honto)

#print axioms crown_cycleFree
#print axioms crown_strict_cap
#print axioms singular_leaf_bank


section Attach
variable {I Z : Type u} {X : I → Type u} (A : ∀ i, SimpleGraph (X i))
    (C : SimpleGraph Z) (a : ∀ i,X i) (slot : I ↪ Z)

abbrev Attached := (Σ i, X i) ⊕ Z

def attachAdj : Attached (X := X) (Z := Z) → Attached (X := X) (Z := Z) → Prop
  | .inl p,.inl q => (sigmaGraph A).Adj p q
  | .inl p,.inr z | .inr z,.inl p => z = slot p.1 ∧ p.2 = a p.1
  | .inr z,.inr w => C.Adj z w

def attach : SimpleGraph (Attached (X := X) (Z := Z)) where
  Adj := attachAdj A C a slot
  symm.symm := by
    rintro (p|z) (q|w) h
    · exact (show (sigmaGraph A).Adj p q from h).symm
    · exact h
    · exact h
    · exact (show C.Adj z w from h).symm
  loopless.irrefl := by
    rintro (p|z) h
    · exact (show (sigmaGraph A).Adj p p from h).ne rfl
    · exact (show C.Adj z z from h).ne rfl

def oldIn (i : I) : A i ↪g attach A C a slot where
  toFun x := .inl ⟨i,x⟩
  inj' := fun _ _ h => (sigmaGraphIn A i).injective (Sum.inl.inj h)
  map_rel_iff' := (sigmaGraphIn A i).map_adj_iff

def crownIn : C ↪g attach A C a slot where
  toFun := Sum.inr
  inj' := Sum.inr_injective
  map_rel_iff' := Iff.rfl

theorem old_fillsStar (i : I) {x : X i} (hx : x ≠ a i) :
    FillsStar (A i) (attach A C a slot) (oldIn A C a slot i) x := by
  apply Set.Subset.antisymm
  · rintro _ ⟨y,hy,rfl⟩
    exact (oldIn A C a slot i).toHom.map_adj hy
  · rintro (⟨j,y⟩|z) hh
    · have h : (sigmaGraph A).Adj ⟨i,x⟩ ⟨j,y⟩ := hh
      obtain ⟨he,hy⟩ := h
      change i = j at he
      subst j
      exact ⟨y,hy,rfl⟩
    · have h : z = slot i ∧ x = a i := hh
      exact (hx h.2).elim

theorem old_in_attach_isometric (i : I) :
    PreservesEDist (A i) (attach A C a slot) (oldIn A C a slot i) := by
  apply anchor_distance_criterion _ {a i}
  · intro x hx
    exact old_fillsStar A C a slot i hx
  · rintro x hx y hy
    have he : x = y := hx.trans hy.symm
    rw [he,edist_self,edist_self]

noncomputable def oldNeighborRead (i : I) (x : X i) :
    (attach A C a slot).neighborSet (oldIn A C a slot i x) →
      (A i).neighborSet x ⊕ PUnit.{u+1}
  | ⟨.inr _,_⟩ => .inr PUnit.unit
  | ⟨.inl ⟨j,y⟩,h⟩ => by
    have hh : (sigmaGraph A).Adj ⟨i,x⟩ ⟨j,y⟩ := h
    let he : i = j := hh.choose
    refine .inl ⟨he.symm ▸ y,?_⟩
    have hy := hh.choose_spec
    cases he
    exact hy

def oldNeighborRebuild (i : I) (x : X i) :
    (A i).neighborSet x ⊕ PUnit.{u+1} → Attached (X := X) (Z := Z)
  | .inl y => oldIn A C a slot i y.val
  | .inr _ => .inr (slot i)

theorem oldNeighbor_spec (i : I) (x : X i)
    (q : (attach A C a slot).neighborSet (oldIn A C a slot i x)) :
    q.val = oldNeighborRebuild A C a slot i x (oldNeighborRead A C a slot i x q) := by
  rcases q with ⟨(⟨j,y⟩|z),h⟩
  · have hh : (sigmaGraph A).Adj ⟨i,x⟩ ⟨j,y⟩ := h
    obtain ⟨he,hy⟩ := hh
    change i = j at he
    subst j
    rfl
  · exact congrArg Sum.inr (show z = slot i ∧ x = a i from h).1

noncomputable def oldNeighbor_inject (i : I) (x : X i) :
    (attach A C a slot).neighborSet (oldIn A C a slot i x) ↪
      (A i).neighborSet x ⊕ PUnit.{u+1} where
  toFun := oldNeighborRead A C a slot i x
  inj' p q h := Subtype.ext ((oldNeighbor_spec A C a slot i x p).trans
    ((congrArg (oldNeighborRebuild A C a slot i x) h).trans (oldNeighbor_spec A C a slot i x q).symm))

theorem old_valency_le (i : I) (x : X i) :
    valency (attach A C a slot) (oldIn A C a slot i x) ≤ valency (A i) x + 1 := by
  simpa only [valency,Cardinal.mk_sum,Cardinal.lift_id,Cardinal.mk_punit]
    using Cardinal.mk_le_of_injective (oldNeighbor_inject A C a slot i x).injective

theorem old_in_attach_valency (i : I) (ha : ℵ₀ ≤ valency (A i) (a i)) :
    PreservesValency (A i) (attach A C a slot) (oldIn A C a slot i) := by
  intro x
  apply le_antisymm
  · exact Cardinal.mk_le_of_injective ((oldIn A C a slot i).mapNeighborSet x).injective
  · by_cases hx : x = a i
    · subst x
      exact (old_valency_le A C a slot i _).trans_eq (Cardinal.add_one_eq ha)
    · apply Cardinal.mk_le_of_surjective (f := (oldIn A C a slot i).mapNeighborSet x)
      rintro ⟨y,hy⟩
      rw [← old_fillsStar A C a slot i hx] at hy
      obtain ⟨z,hz,he⟩ := hy
      exact ⟨⟨z,hz⟩,Subtype.ext he⟩

def connectorNeighborRead (z : Z) :
    (attach A C a slot).neighborSet (crownIn A C a slot z) → C.neighborSet z ⊕ PUnit.{u+1}
  | ⟨.inl _,_⟩ => .inr PUnit.unit
  | ⟨.inr w,h⟩ => .inl ⟨w,h⟩

theorem connectorNeighborRead_inj (z : Z) : Function.Injective (connectorNeighborRead A C a slot z) := by
  rintro ⟨(⟨i,x⟩|v),h⟩ ⟨(⟨j,y⟩|w),k⟩ e
  · have h' : z = slot i ∧ x = a i := h
    have k' : z = slot j ∧ y = a j := k
    have hij := slot.injective (h'.1.symm.trans k'.1)
    subst j
    obtain ⟨_,rfl⟩ := h'
    obtain ⟨_,rfl⟩ := k'
    rfl
  · contradiction
  · contradiction
  · exact Subtype.ext (congrArg Sum.inr (congrArg Subtype.val (Sum.inl.inj e)))

theorem connector_valency_le (z : Z) :
    valency (attach A C a slot) (crownIn A C a slot z) ≤ valency C z + 1 := by
  simpa only [valency,Cardinal.mk_sum,Cardinal.lift_id,Cardinal.mk_punit]
    using Cardinal.mk_le_of_injective (connectorNeighborRead_inj A C a slot z)

theorem attach_connected (hC : C.Connected) (hA : ∀ i, (A i).Connected) :
    (attach A C a slot).Connected := by
  obtain ⟨z⟩ := hC.nonempty
  apply (connected_iff_exists_forall_reachable _).mpr
  refine ⟨crownIn A C a slot z,?_⟩
  rintro (⟨i,x⟩|w)
  · have he : (attach A C a slot).Adj (crownIn A C a slot (slot i)) (oldIn A C a slot i (a i)) :=
      ⟨rfl,rfl⟩
    exact ((hC z (slot i)).map (crownIn A C a slot).toHom).trans
      (he.reachable.trans ((hA i (a i) x).map (oldIn A C a slot i).toHom))
  · exact (hC z w).map (crownIn A C a slot).toHom

theorem attach_cap {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ)
    (hA : ∀ i x, valency (A i) x < κ) (hC : ∀ z, valency C z < κ) :
    ∀ x, valency (attach A C a slot) x < κ := by
  rintro (⟨i,x⟩|z)
  · exact (old_valency_le A C a slot i x).trans_lt (Cardinal.add_one_lt_of_lt hκ (hA i x))
  · exact (connector_valency_le A C a slot z).trans_lt (Cardinal.add_one_lt_of_lt hκ (hC z))

theorem attach_edge_bridge (i : I) :
    (attach A C a slot).IsBridge s(oldIn A C a slot i (a i),crownIn A C a slot (slot i)) := by
  let O : Attached (X := X) (Z := Z) → Prop
    | .inl p => p.1 = i
    | .inr _ => False
  apply bridge_of_unique_cut O rfl (by exact id)
  rintro (⟨j,x⟩|z) (⟨k,y⟩|w) h hx hy
  · obtain ⟨he,_⟩ := (show (sigmaGraph A).Adj ⟨j,x⟩ ⟨k,y⟩ from h)
    change j = k at he
    exact (hy (he.symm.trans hx)).elim
  · have hh : w = slot j ∧ x = a j := h
    change j = i at hx
    subst j
    obtain ⟨rfl,rfl⟩ := hh
    rfl
  · exact hx.elim
  · exact hx.elim

theorem attach_size {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ) (hI : Cardinal.mk I ≤ κ)
    (hX : ∀ i, Cardinal.mk (X i) ≤ κ) (hZ : Cardinal.mk Z = κ) :
    Cardinal.mk (Attached (X := X) (Z := Z)) = κ := by
  have hh : Cardinal.mk (Σ i,X i) ≤ κ := by
    rw [Cardinal.mk_sigma]
    apply (Cardinal.sum_le_sum _ _ hX).trans
    rw [Cardinal.sum_const']
    exact (mul_le_mul' hI (le_refl κ)).trans_eq (Cardinal.mul_eq_self hκ)
  rw [Cardinal.mk_sum,Cardinal.lift_id,Cardinal.lift_id,hZ,Cardinal.add_eq_max' hκ,max_eq_right hh]

#print axioms old_in_attach_isometric
#print axioms old_in_attach_valency
#print axioms attach_edge_bridge
#print axioms attach_size

end Attach


section AttachBridge
variable {I Z : Type u} {X : I → Type u} (A : ∀ i, SimpleGraph (X i))
    (C : SimpleGraph Z) (a : ∀ i,X i) (slot : I ↪ Z)

def attachProjection : Attached (X := X) (Z := Z) → Z :=
  Sum.elim (fun p => slot p.1) id

theorem attach_deleted_projects {v w : Z} {x y : Attached (X := X) (Z := Z)}
    (h : ((attach A C a slot).deleteEdges {s(Sum.inr v,Sum.inr w)}).Adj x y) :
    (C.deleteEdges {s(v,w)}).Reachable (attachProjection slot x) (attachProjection slot y) := by
  obtain ⟨hadj,hdel⟩ := deleteEdges_adj.mp h
  rcases x with (⟨i,x⟩|z) <;> rcases y with (⟨j,y⟩|t)
  · obtain ⟨hh,_⟩ := (show (sigmaGraph A).Adj ⟨i,x⟩ ⟨j,y⟩ from hadj)
    change i = j at hh
    subst j
    exact Reachable.refl _
  · have hh : t = slot i ∧ x = a i := hadj
    rw [hh.1]
    exact Reachable.refl _
  · have hh : z = slot j ∧ y = a j := hadj
    rw [hh.1]
    exact Reachable.refl _
  · have h' : (C.deleteEdges {s(v,w)}).Adj z t := by
      refine deleteEdges_adj.mpr ⟨hadj,?_⟩
      intro hz
      exact hdel (Set.mem_singleton_iff.mpr (congrArg (Sym2.map Sum.inr) (Set.mem_singleton_iff.mp hz)))
    exact h'.reachable

theorem connector_edge_stays_bridge {v w : Z} (h : C.IsBridge s(v,w)) :
    (attach A C a slot).IsBridge s(crownIn A C a slot v,crownIn A C a slot w) := by
  apply isBridge_iff.mpr
  rintro ⟨p⟩
  have project {x y : Attached (X := X) (Z := Z)}
      (p : ((attach A C a slot).deleteEdges {s(Sum.inr v,Sum.inr w)}).Walk x y) :
      (C.deleteEdges {s(v,w)}).Reachable (attachProjection slot x) (attachProjection slot y) := by
    induction p with
    | nil => exact Reachable.refl _
    | cons h _ ih => exact (attach_deleted_projects A C a slot h).trans ih
  exact isBridge_iff.mp h (project p)

/-- After attaching once at each anchor, any cycle that touches an old
vertex stays in the same old fiber if the connector is a tree. -/
theorem noConnectorCycle {v : Attached (X := X) (Z := Z)}
    (hC : ∀ ⦃x y⦄, C.Adj x y → C.IsBridge s(x,y)) (p : (attach A C a slot).Walk v v) (hp : p.IsCycle) :
    ∃ i : I, ∀ x ∈ p.support, ∃ z : X i, x = oldIn A C a slot i z := by
  have hNo (x y : Attached (X := X) (Z := Z)) (h : s(x,y) ∈ p.edges) :
      ∃ (i : I) (z w : X i), x = oldIn A C a slot i z ∧ y = oldIn A C a slot i w := by
    have hj := p.adj_of_mem_edges h
    rcases x with (⟨i,x⟩|z) <;> rcases y with (⟨j,y⟩|w)
    · have hj' : (sigmaGraph A).Adj ⟨i,x⟩ ⟨j,y⟩ := hj
      obtain ⟨hij,_⟩ := hj'
      change i = j at hij
      subst j
      exact ⟨i,x,y,rfl,rfl⟩
    · have he : w = slot i ∧ x = a i := hj
      obtain ⟨rfl,rfl⟩ := he
      exact ((attach_edge_bridge A C a slot i).notMem_edges_of_isCycle hp h).elim
    · have he : z = slot j ∧ y = a j := hj
      obtain ⟨rfl,rfl⟩ := he
      rw [Sym2.eq_swap] at h
      exact ((attach_edge_bridge A C a slot j).notMem_edges_of_isCycle hp h).elim
    · exact ((connector_edge_stays_bridge A C a slot (hC hj)).notMem_edges_of_isCycle hp h).elim
  obtain ⟨i,x,y,hv,_⟩ := hNo v p.snd (mk_start_snd_mem_edges hp.not_nil)
  refine ⟨i,?_⟩
  have walk {u w : Attached (X := X) (Z := Z)} (q : (attach A C a slot).Walk u w)
      (hq : q.edges ⊆ p.edges) (hu : ∃ z : X i, u = oldIn A C a slot i z) :
      ∀ v ∈ q.support, ∃ z : X i, v = oldIn A C a slot i z := by
    induction q with
    | nil => simpa using hu
    | @cons u v w h q ih =>
      have he : s(u,v) ∈ p.edges := hq (by simp)
      obtain ⟨j,a',b',hu',hv'⟩ := hNo u v he
      obtain ⟨a,ha⟩ := hu
      have hj : i = j := congrArg Sigma.fst (Sum.inl.inj (ha.symm.trans hu'))
      subst j
      intro x hx
      rcases List.mem_cons.mp hx with rfl|hx
      · exact ⟨a,ha⟩
      · exact ih (fun _ hz => hq (List.mem_cons_of_mem _ hz)) ⟨b',hv'⟩ x hx
  exact walk p (List.Subset.refl _) ⟨x,hv⟩

end AttachBridge

section InfiniteAnchor

variable (G : SimpleGraph V)
def walkLayers (r : V) : ℕ → Set V
  | 0 => {r}
  | n + 1 => ⋃ v ∈ walkLayers r n, G.neighborSet v

theorem walk_mem_layer {r x : V} (p : G.Walk x r) : x ∈ walkLayers G r p.length := by
  induction p with
  | nil => exact Set.mem_singleton _
  | @cons x y z h p ih =>
    rw [length_cons,walkLayers]
    exact Set.mem_iUnion.mpr ⟨y,Set.mem_iUnion.mpr ⟨ih,h.symm⟩⟩

theorem countable_walkLayers (h : ∀ x, (G.neighborSet x).Countable) (r : V) (n : ℕ) :
    (walkLayers G r n).Countable := by
  induction n with
  | zero => exact Set.countable_singleton _
  | succ n ih => exact ih.biUnion (fun x _ => h x)

theorem infinite_anchor (hG : G.Connected) (hV : ℵ₀ < Cardinal.mk V) :
    ∃ x, ℵ₀ ≤ valency G x := by
  by_contra! h
  have hc (x : V) : (G.neighborSet x).Countable :=
    Cardinal.mk_le_aleph0_iff.mp (h x).le
  let r := Classical.choice hG.nonempty
  have hcov : (⋃ n : ℕ, walkLayers G r n) = Set.univ := by
    apply Set.eq_univ_of_forall
    intro x
    obtain ⟨p⟩ := hG x r
    exact Set.mem_iUnion.mpr ⟨p.length,walk_mem_layer G p⟩
  have hc' : (⋃ n : ℕ, walkLayers G r n).Countable :=
    Set.countable_iUnion (countable_walkLayers G hc r)
  rw [hcov] at hc'
  exact hV.not_ge (Cardinal.mk_le_aleph0_iff.mpr (Set.countable_univ_iff.mp hc'))

end InfiniteAnchor

/-- The exact compact-size graph connector at arbitrary singular κ, with
all edge maps remaining globally isometric and preserving actual valencies. -/
theorem singular_attach {κ : Cardinal.{u}} {I : Type u} {X : I → Type u}
    (hκ : κ.IsSingular) (hI : Cardinal.mk I ≤ κ) (A : ∀ i, SimpleGraph (X i))
    (hAX : ∀ i, Cardinal.mk (X i) = κ) (hAC : ∀ i, (A i).Connected)
    (hAV : ∀ i x, valency (A i) x < κ) :
    ∃ (Z : Type u) (C : SimpleGraph Z) (a : ∀ i,X i) (s : I ↪ Z),
      Cardinal.mk (Attached (X := X) (Z := Z)) = κ ∧
      (attach A C a s).Connected ∧
      (∀ x, valency (attach A C a s) x < κ) ∧
      (∀ i, PreservesEDist (A i) (attach A C a s) (oldIn A C a s i) ∧
        PreservesValency (A i) (attach A C a s) (oldIn A C a s i)) ∧
      (∀ ⦃x y : Z⦄, C.Adj x y → C.IsBridge s(x,y)) := by
  classical
  obtain ⟨J,L,hJ,hL,hLeaves⟩ := singular_leaf_bank hκ
  have hlt : ℵ₀ < κ := hκ.aleph0_le.lt_of_ne (fun h => Cardinal.not_isSingular_aleph0 (h.symm ▸ hκ))
  have hi (i : I) := infinite_anchor (A i) (hAC i) (hAX i ▸ hlt)
  let a (i : I) := (hi i).choose
  let e : I ↪ Leaves L := Classical.choice ((Cardinal.le_def _ _).mp (hI.trans_eq hLeaves.symm))
  let slot := e.trans (leafEmbedding L)
  refine ⟨Crown L,crown L,a,slot,attach_size hκ.aleph0_le hI
      (fun i => (hAX i).le) (crown_size L hκ.aleph0_le hJ.le hLeaves),
    attach_connected _ _ _ _ (crown_connected L) hAC,
    attach_cap _ _ _ _ hκ.aleph0_le hAV (crown_strict_cap L hκ.aleph0_le hJ hL),
    fun i => ⟨old_in_attach_isometric _ _ _ _ i,old_in_attach_valency _ _ _ _ i (hi i).choose_spec⟩,
    fun {_ _} h => crown_edge_bridge L h⟩

#print axioms infinite_anchor
#print axioms noConnectorCycle
#print axioms singular_attach


section BlockTransport
open SplitCompletion

theorem map_eq_of_support_range {K : SimpleGraph V} (f : U ↪ V) (h : K.support ⊆ Set.range f) :
    (K.comap f).map f = K := by
  apply le_antisymm (map_comap_le _ _)
  intro x y hxy
  obtain ⟨u,hu⟩ := h hxy.left_mem_support
  obtain ⟨v,hv⟩ := h hxy.right_mem_support
  exact (map_adj f _ _ _).mpr ⟨u,v,by simpa [hu,hv] using hxy,hu,hv⟩

theorem nonseparable_iso {K : SimpleGraph U} {F : SimpleGraph V} (e : K ≃g F)
    (h : OrdinaryBlocks.Nonseparable K) : OrdinaryBlocks.Nonseparable F := by
  have he : K.map e.toEquiv.toEmbedding = F := by
    ext x y
    rw [map_adj]
    constructor
    · rintro ⟨u,v,h,hu,hv⟩
      exact hu ▸ hv ▸ e.toHom.map_adj h
    · intro h
      exact ⟨e.symm x,e.symm y,e.symm.toHom.map_adj h,e.apply_symm_apply x,e.apply_symm_apply y⟩
  rw [← he]
  exact nonseparable_map _ h

theorem walk_support_of_support_start {K : SimpleGraph V} {x y : V} (p : K.Walk x y)
    (hx : x ∈ K.support) : ∀ z ∈ p.support, z ∈ K.support := by
  induction p with
  | nil => simpa using hx
  | cons h p ih =>
    intro z hz
    rcases List.mem_cons.mp hz with rfl|hz
    · exact hx
    · exact ih h.right_mem_support z hz

theorem nonseparable_induce_of_support_subset {K : SimpleGraph V} {s : Set V}
    (hs : K.support ⊆ s) (h : OrdinaryBlocks.Nonseparable K) :
    OrdinaryBlocks.Nonseparable (K.induce s) := by
  obtain ⟨x,y,hxy⟩ := h.hasEdge
  refine ⟨⟨⟨x,hs hxy.left_mem_support⟩,⟨y,hs hxy.right_mem_support⟩,hxy⟩,?_,?_⟩
  · intro x y hx hy
    have hx' : x.val ∈ K.support := K.support_induce_subset_coe_preimage_support s hx
    have hy' : y.val ∈ K.support := K.support_induce_subset_coe_preimage_support s hy
    obtain ⟨p⟩ := h.connected hx' hy'
    exact ⟨p.induce s (fun z hz => hs (walk_support_of_support_start p hx' z hz))⟩
  · intro x y z hx hy hxz hyz
    have hx' : x.val ∈ K.support := K.support_induce_subset_coe_preimage_support s hx
    have hy' : y.val ∈ K.support := K.support_induce_subset_coe_preimage_support s hy
    obtain ⟨p⟩ := h.deletion hx' hy' (fun he => hxz (Subtype.ext he)) (fun he => hyz (Subtype.ext he))
    let q := p.mapLe (OrdinaryBlocks.restrictEdges_le K (· ≠ z.val))
    have he : q.support = p.support := support_mapLe_eq_support _ p
    have hf (w : V) (hw : w ∈ p.support) : w ∈ s :=
      hs (walk_support_of_support_start q hx' w (he.symm ▸ hw))
    let J := (OrdinaryBlocks.restrictEdges K (· ≠ z.val)).induce s
    let f : J →g OrdinaryBlocks.restrictEdges (K.induce s) (· ≠ z) :=
      ⟨id,fun h => ⟨h.1,fun he => h.2.1 (congrArg Subtype.val he),fun he => h.2.2 (congrArg Subtype.val he)⟩⟩
    exact ⟨(p.induce s hf).map f⟩

theorem nonseparable_comap_of_support_range {K : SimpleGraph V} (f : U ↪ V)
    (hs : K.support ⊆ Set.range f) (h : OrdinaryBlocks.Nonseparable K) :
    OrdinaryBlocks.Nonseparable (K.comap f) := by
  let e : K.comap f ↪g K := ⟨f,Iff.rfl⟩
  exact nonseparable_iso e.isoInduceRange.symm (nonseparable_induce_of_support_subset hs h)

/-- Block transfer along an induced embedding, in the inward direction
when the entire support of a true maximal block is inside the image. -/
theorem maximalBlock_comap_of_support_range {K : SimpleGraph V} {G : SimpleGraph U} {H : SimpleGraph V}
    (f : G ↪g H) (hs : K.support ⊆ Set.range f)
    (hK : OrdinaryBlocks.IsMaximalBlock H K) :
    OrdinaryBlocks.IsMaximalBlock G (K.comap f) := by
  obtain ⟨hle,hN,hmax⟩ := hK
  refine ⟨fun _ _ he => f.map_adj_iff.mp (hle he),nonseparable_comap_of_support_range f.toEmbedding hs hN,?_⟩
  intro L hLG hKL hL
  have hl : L.map f.toEmbedding ≤ H := by
    apply map_le_iff_le_comap.mpr
    exact fun _ _ he => f.toHom.map_adj (hLG he)
  have hm : K ≤ L.map f.toEmbedding := by
    rw [← map_eq_of_support_range f.toEmbedding hs]
    exact SimpleGraph.map_monotone _ hKL
  exact map_le_iff_le_comap.mp (hmax _ hl hm (nonseparable_map _ hL))

#print axioms nonseparable_induce_of_support_subset
#print axioms maximalBlock_comap_of_support_range
end BlockTransport


section AttachmentBlocks
open SplitCompletion

variable {I Z : Type u} {X : I → Type u} (A : ∀ i, SimpleGraph (X i))
    (C : SimpleGraph Z) (a : ∀ i,X i) (slot : I ↪ Z)

theorem nonbridge_attached_fiber (hC : ∀ ⦃x y⦄, C.Adj x y → C.IsBridge s(x,y))
    {p q : Attached (X := X) (Z := Z)} (h : (attach A C a slot).Adj p q)
    (hn : ¬(attach A C a slot).IsBridge s(p,q)) :
    ∃ (i : I) (x y : X i), p = oldIn A C a slot i x ∧ q = oldIn A C a slot i y := by
  rcases p with (⟨i,x⟩|z) <;> rcases q with (⟨j,y⟩|w)
  · obtain ⟨he,_⟩ := (show (sigmaGraph A).Adj ⟨i,x⟩ ⟨j,y⟩ from h)
    change i = j at he
    subst j
    exact ⟨i,x,y,rfl,rfl⟩
  · obtain ⟨rfl,rfl⟩ := (show w = slot i ∧ x = a i from h)
    exact (hn (attach_edge_bridge A C a slot i)).elim
  · obtain ⟨rfl,rfl⟩ := (show z = slot j ∧ y = a j from h)
    rw [Sym2.eq_swap] at hn
    exact (hn (attach_edge_bridge A C a slot j)).elim
  · exact (hn (connector_edge_stays_bridge A C a slot (hC h))).elim

theorem maximal_nontrivial_support_in_fiber
    (hC : ∀ ⦃x y⦄, C.Adj x y → C.IsBridge s(x,y))
    {K : SimpleGraph (Attached (X := X) (Z := Z))}
    (hK : OrdinaryBlocks.IsMaximalBlock (attach A C a slot) K) (hn : Nontrivial K.edgeSet) :
    ∃ i : I, K.support ⊆ Set.range (oldIn A C a slot i) := by
  have nbridge (e : Sym2 (Attached (X := X) (Z := Z))) (he : e ∈ K.edgeSet) :
      ¬(attach A C a slot).IsBridge e := by
    obtain ⟨b,h⟩ := (OrdinaryBlocks.maximal_iff_piece _ _).mp hK
    subst K
    exact nontrivial_tag_no_bridge hn e he
  have hf {x y : Attached (X := X) (Z := Z)} (he : K.Adj x y) :=
    nonbridge_attached_fiber A C a slot hC (hK.1 he) (nbridge s(x,y) he)
  obtain ⟨p,q,hAdj⟩ := hK.2.1.hasEdge
  obtain ⟨i,x,_,hp,_⟩ := hf hAdj
  refine ⟨i,fun y hy => ?_⟩
  obtain ⟨w⟩ := hK.2.1.connected hAdj.left_mem_support hy
  have hw {p q : Attached (X := X) (Z := Z)} (w : K.Walk p q)
      (h : p ∈ Set.range (oldIn A C a slot i)) : q ∈ Set.range (oldIn A C a slot i) := by
    induction w with
    | nil => exact h
    | @cons p r q he w ih =>
      obtain ⟨j,a,b,hp,hr⟩ := hf he
      obtain ⟨x,hh⟩ := h
      have hij : i = j := congrArg Sigma.fst (Sum.inl.inj (hh.trans hp))
      subst j
      exact ih ⟨b,hr.symm⟩
  exact hw w ⟨x,hp.symm⟩

theorem maximal_nontrivial_attachment_comap
    (hC : ∀ ⦃x y⦄, C.Adj x y → C.IsBridge s(x,y))
    {K : SimpleGraph (Attached (X := X) (Z := Z))}
    (hK : OrdinaryBlocks.IsMaximalBlock (attach A C a slot) K) (hn : Nontrivial K.edgeSet) :
    ∃ (i : I) (L : SimpleGraph (X i)),
      OrdinaryBlocks.IsMaximalBlock (A i) L ∧ K = L.map (oldIn A C a slot i).toEmbedding := by
  obtain ⟨i,hi⟩ := maximal_nontrivial_support_in_fiber A C a slot hC hK hn
  let f := oldIn A C a slot i
  exact ⟨i,K.comap f,maximalBlock_comap_of_support_range f hi hK,
    (map_eq_of_support_range f.toEmbedding hi).symm⟩

#print axioms maximal_nontrivial_attachment_comap

end AttachmentBlocks

end IU.Root.BlockIncidence.InternalSparse.SparseConnector

