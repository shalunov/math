module
public import BlockIncidenceUnfold
public import UniformSubdivisionTransport
public import Mathlib.Tactic.FinCases

@[expose] public section

namespace IU.Root.BlockIncidence.WitnessDecoder
open SimpleGraph
open scoped Cardinal
universe w
variable {W : Type w}

/-- Direct endpoints have even finite degree or infinite degree. -/
def EndOK (H : SimpleGraph W) (x : W) : Prop :=
  ℵ₀ ≤ valency H x ∨ ∃ n : ℕ, valency H x = (↑(n+n) : Cardinal.{w})

theorem EndOK.not_three {H : SimpleGraph W} {x : W} (h : EndOK H x) :
    valency H x ≠ 3 := by
  intro he
  rcases h with h | ⟨n,hn⟩
  · rw [he] at h
    exact (Cardinal.natCast_lt_aleph0 (n := 3)).not_ge h
  · have hh : n+n = 3 := by exact_mod_cast hn.symm.trans he
    omega

/-- The exact printed local witness on an arbitrary host:
a degree-three point whose three neighbors induce just the direct edge,
and the two endpoints satisfy the stated degree test. -/
structure Witness (H : SimpleGraph W) (q b x y : W) : Prop where
  three : valency H q = 3
  edge : H.Adj x y
  notLeft : ¬ H.Adj x b
  notRight : ¬ H.Adj y b
  left_ne : x ≠ b
  right_ne : y ≠ b
  neighborhood : ∀ z, H.Adj q z ↔ z = x ∨ z = y ∨ z = b
  leftOK : EndOK H x
  rightOK : EndOK H y

theorem Witness.swap {H : SimpleGraph W} {q b x y : W} (h : Witness H q b x y) :
    Witness H q b y x :=
  ⟨h.three,h.edge.symm,h.notRight,h.notLeft,h.right_ne,h.left_ne,
    fun z => (h.neighborhood z).trans (by tauto),h.rightOK,h.leftOK⟩

theorem Witness.adj_left {H : SimpleGraph W} {q b x y : W} (h : Witness H q b x y) :
    H.Adj x q := ((h.neighborhood x).mpr (Or.inl rfl)).symm

theorem Witness.adj_tag {H : SimpleGraph W} {q b x y : W} (h : Witness H q b x y) :
    H.Adj b q := ((h.neighborhood b).mpr (Or.inr (Or.inr rfl))).symm

/-- A witness and one incident old endpoint determine the other endpoint
and its block index, even with extraneous incidences elsewhere. -/
theorem Witness.local_unique {H : SimpleGraph W} {q b c x y z : W}
    (h : Witness H q b x y) (h' : Witness H q c x z) : b = c ∧ y = z := by
  have hY : z = y := by
    rcases (h.neighborhood z).mp ((h'.neighborhood z).mpr (Or.inr (Or.inl rfl))) with hz | hz | hz
    · exact (h'.edge.ne hz.symm).elim
    · exact hz
    · exact (h.notLeft (hz ▸ h'.edge)).elim
  have hc : c = b := by
    rcases (h.neighborhood c).mp ((h'.neighborhood c).mpr (Or.inr (Or.inr rfl))) with hc | hc | hc
    · exact (h'.left_ne hc.symm).elim
    · exact (h'.right_ne (hY.trans hc.symm)).elim
    · exact hc
  exact ⟨hc.symm,hY.symm⟩

def piece (H : SimpleGraph W) (b : W) : SimpleGraph W where
  Adj x y := ∃ q, Witness H q b x y
  symm.symm := fun _ _ ⟨q,h⟩ => ⟨q,h.swap⟩
  loopless.irrefl := fun _ ⟨_,h⟩ => h.edge.ne rfl

def endpointSet (H : SimpleGraph W) (b : W) : Set W := {x | ∃ y, (piece H b).Adj x y}

def decoded (H : SimpleGraph W) : System W W where
  members := endpointSet H
  piece := piece H
  supported := fun {_b x y} h => ⟨⟨y,h⟩,⟨x,h.symm⟩⟩

def actualWitnesses (H : SimpleGraph W) (x : W) : Set W :=
  {q | ∃ b y, Witness H q b x y}

theorem actualWitnesses_subset (H : SimpleGraph W) (x : W) :
    actualWitnesses H x ⊆ H.neighborSet x := by
  rintro q ⟨b,y,h⟩
  exact h.adj_left

/-- The true decoded aggregate degree counts each witness at most once
at a fixed old endpoint, not once per spurious candidate block. -/
noncomputable def packetToActualWitness (H : SimpleGraph W) (x : W) :
    (decoded H).DegreePacket x ↪ actualWitnesses H x := by
  let w (p : (decoded H).DegreePacket x) : W := p.2.property.choose
  have hw (p : (decoded H).DegreePacket x) : Witness H (w p) p.1 x p.2.val :=
    p.2.property.choose_spec
  refine ⟨fun p => ⟨w p,⟨p.1,p.2.val,hw p⟩⟩,?_⟩
  rintro ⟨b,y⟩ ⟨c,z⟩ h
  have hEq : w ⟨b,y⟩ = w ⟨c,z⟩ :=
    congrArg (fun q : actualWitnesses H x => q.val) h
  have hh := (hw ⟨c,z⟩)
  rw [← hEq] at hh
  have hE := (hw ⟨b,y⟩).local_unique hh
  change b = c ∧ y.val = z.val at hE
  obtain ⟨rfl,hE⟩ := hE
  have hS : y = z := Subtype.ext hE
  cases hS
  rfl

theorem packet_le_witness_count (H : SimpleGraph W) (x : W) :
    Cardinal.mk ((decoded H).DegreePacket x) ≤ Cardinal.mk (actualWitnesses H x) :=
  Cardinal.mk_le_of_injective (packetToActualWitness H x).injective

theorem packet_le_ambient (H : SimpleGraph W) (x : W) :
    Cardinal.mk ((decoded H).DegreePacket x) ≤ valency H x :=
  (packet_le_witness_count H x).trans (Cardinal.mk_subtype_le_of_subset (actualWitnesses_subset H x))

abbrev TagWitness (H : SimpleGraph W) (b : W) :=
  {q : H.neighborSet b // valency H q.val = 3}

/-- Every point in the decoded piece has some actual witness adjacent to
its index; count through this neighborhood rather than through W². -/
theorem endpointSet_le_tag (H : SimpleGraph W) (b : W) :
    Cardinal.mk (endpointSet H b) ≤ valency H b * 3 := by
  classical
  let h (x : endpointSet H b) := x.property.choose_spec.choose_spec
  let f (x : endpointSet H b) : Σ q : TagWitness H b, H.neighborSet q.val.val :=
    ⟨⟨⟨x.property.choose_spec.choose,(h x).adj_tag⟩,(h x).three⟩,
      ⟨x.val,(h x).adj_left.symm⟩⟩
  have hf : Function.Injective f := by
    intro x y he
    exact Subtype.ext (congrArg (fun z : Σ q : TagWitness H b, H.neighborSet q.val.val => z.2.val) he)
  have hCard : Cardinal.mk (TagWitness H b) ≤ valency H b := Cardinal.mk_subtype_le _
  refine (Cardinal.mk_le_of_injective hf).trans ?_
  rw [Cardinal.mk_sigma]
  have hN : (fun q : TagWitness H b => Cardinal.mk (H.neighborSet q.val.val)) =
      fun _ : TagWitness H b => (3 : Cardinal.{w}) := funext fun q => q.property
  rw [hN,Cardinal.sum_const']
  exact mul_le_mul' hCard le_rfl

theorem endpointSet_lt_cap (H : SimpleGraph W) (b : W) {κ : Cardinal.{w}}
    (hκ : ℵ₀ < κ) (hB : valency H b < κ) :
    Cardinal.mk (endpointSet H b) < κ := by
  let m := max (valency H b) ℵ₀
  have hm : m < κ := max_lt hB hκ
  apply (endpointSet_le_tag H b).trans_lt
  exact ((mul_le_mul' (le_max_left _ _) ((Cardinal.natCast_lt_aleph0 (n := 3)).le.trans (le_max_right _ _))).trans_eq
    (Cardinal.mul_eq_self (le_max_right _ _))).trans_lt hm

#print axioms packet_le_witness_count
#print axioms packet_le_ambient
#print axioms endpointSet_lt_cap
end IU.Root.BlockIncidence.WitnessDecoder

namespace IU.Root.BlockIncidence.WitnessDecoder

open SimpleGraph EdgeOrientation
open scoped Cardinal
universe v
variable {V B : Type v} (S : System V B)
noncomputable section

abbrev EdgeSlot := Σ b : B,(S.piece b).edgeSet

def slotEdge (e : EdgeSlot S) : S.graph.edgeSet :=
  ⟨e.2.val,SimpleGraph.edgeSet_mono (S.piece_le _) e.2.property⟩

theorem unique_piece {x y : V} {b c : B} (hS : CycleFree S.incidence)
    (hb : (S.piece b).Adj x y) (hc : (S.piece c).Adj x y) : b = c := by
  obtain ⟨hx,hy⟩ := S.supported hb
  obtain ⟨hx',hy'⟩ := S.supported hc
  let p : S.incidence.Walk (.inl x) (.inl y) :=
    Walk.cons (S.pointPiece hx) (Walk.cons (S.pointPiece hy).symm .nil)
  let q : S.incidence.Walk (.inl x) (.inl y) :=
    Walk.cons (S.pointPiece hx') (Walk.cons (S.pointPiece hy').symm .nil)
  have hp : p.IsPath := by
    change (Walk.cons (S.pointPiece hx) (Walk.cons (S.pointPiece hy).symm .nil)).IsPath
    simp [SimpleGraph.Walk.isPath_def, hb.ne]
  have hq : q.IsPath := by
    change (Walk.cons (S.pointPiece hx') (Walk.cons (S.pointPiece hy').symm .nil)).IsPath
    simp [SimpleGraph.Walk.isPath_def, hc.ne]
  exact Sum.inr.inj (congrArg Walk.snd (hS.unique_walk_path p q hp hq))

theorem slotEdge_injective (hS : CycleFree S.incidence) :
    Function.Injective (slotEdge S) := by
  rintro ⟨b,e⟩ ⟨c,f⟩ h
  have hh : e.val = f.val := congrArg Subtype.val h
  have hf : (S.piece c).Adj (left e) (right e) := by
    change s(left e,right e) ∈ (S.piece c).edgeSet
    rw [← represent e,hh]
    exact f.property
  have hb := unique_piece S hS (adjacent e) hf
  subst c
  exact congrArg (fun d : (S.piece b).edgeSet => (⟨b,d⟩ : EdgeSlot S)) (Subtype.ext hh)

theorem slotEdge_surjective : Function.Surjective (slotEdge S) := by
  intro e
  obtain ⟨b,hb⟩ := SimpleGraph.iSup_adj.mp (adjacent e)
  refine ⟨⟨b,midpoint hb⟩,Subtype.ext ?_⟩
  exact (represent e).symm

def slotEdgeEquiv (hS : CycleFree S.incidence) : EdgeSlot S ≃ S.graph.edgeSet :=
  Equiv.ofBijective (slotEdge S) ⟨slotEdge_injective S hS,slotEdge_surjective S⟩

abbrev IncidentSlot (x : V) := {e : EdgeSlot S // x ∈ e.2.val}

def incidentSlotEquiv (hS : CycleFree S.incidence) (x : V) :
    IncidentSlot S x ≃ S.graph.incidenceSet x := by
  let f (e : IncidentSlot S x) : S.graph.incidenceSet x :=
    ⟨e.val.2.val,⟨(slotEdge S e.val).property,e.property⟩⟩
  refine Equiv.ofBijective f ⟨?_,?_⟩
  · intro a b h
    exact Subtype.ext (slotEdge_injective S hS (Subtype.ext
      (congrArg (fun z : S.graph.incidenceSet x => z.val) h)))
  · intro y
    have hY : y.val ∈ S.graph.edgeSet ∧ x ∈ y.val := y.property
    obtain ⟨e,he⟩ := slotEdge_surjective S ⟨y.val,hY.1⟩
    have hv : e.2.val = y.val := congrArg Subtype.val he
    exact ⟨⟨e,hv.symm ▸ hY.2⟩,Subtype.ext hv⟩

abbrev CodeVertex := V ⊕ (B ⊕ EdgeSlot S)

def original (x : V) : CodeVertex S := .inl x
def index (b : B) : CodeVertex S := .inr (.inl b)
def mark (e : EdgeSlot S) : CodeVertex S := .inr (.inr e)

def codeAdj : CodeVertex S → CodeVertex S → Prop
  | .inl x,.inl y => S.graph.Adj x y
  | .inl x,.inr (.inr e) | .inr (.inr e),.inl x => x ∈ e.2.val
  | .inr (.inl b),.inr (.inr e) | .inr (.inr e),.inr (.inl b) => b = e.1
  | _,_ => False

def code : SimpleGraph (CodeVertex S) where
  Adj := codeAdj S
  symm.symm := by
    rintro (x|(b|e)) (y|(c|f)) h <;> try exact h
    exact h.symm
  loopless.irrefl := by
    rintro (x|(b|e)) h <;> try exact h
    exact h.ne rfl

def originalStarEquiv (x : V) :
    (code S).neighborSet (original S x) ≃ (S.graph.neighborSet x ⊕ IncidentSlot S x) where
  toFun
    | ⟨.inl y,h⟩ => .inl ⟨y,h⟩
    | ⟨.inr (.inl _),h⟩ => False.elim h
    | ⟨.inr (.inr e),h⟩ => .inr ⟨e,h⟩
  invFun
    | .inl y => ⟨original S y.val,y.property⟩
    | .inr e => ⟨mark S e.val,e.property⟩
  left_inv := by
    rintro ⟨(y|(b|e)),h⟩
    · rfl
    · exact h.elim
    · rfl
  right_inv := by rintro (y|e) <;> rfl

theorem original_valency (hS : CycleFree S.incidence) (x : V) :
    valency (code S) (original S x) = valency S.graph x + valency S.graph x := by
  classical
  have hi := Cardinal.mk_congr ((incidentSlotEquiv S hS x).trans (S.graph.incidenceSetEquivNeighborSet x))
  rw [valency,Cardinal.mk_congr (originalStarEquiv S x),Cardinal.mk_sum,Cardinal.lift_id,
    Cardinal.lift_id,hi]
  rfl

theorem original_EndOK (hS : CycleFree S.incidence) (x : V) :
    EndOK (code S) (original S x) := by
  rw [EndOK,original_valency S hS x]
  by_cases h : ℵ₀ ≤ valency S.graph x
  · exact Or.inl (h.trans le_self_add)
  · have hf : valency S.graph x < ℵ₀ := lt_of_not_ge h
    obtain ⟨n,hn⟩ := Cardinal.lt_aleph0.mp hf
    exact Or.inr ⟨n,by rw [hn,Nat.cast_add]⟩

theorem mark_neighbors (e : EdgeSlot S) (z : CodeVertex S) :
    (code S).Adj (mark S e) z ↔
      z = original S (left e.2) ∨ z = original S (right e.2) ∨ z = index S e.1 := by
  rcases z with (x|(b|d))
  · change x ∈ e.2.val ↔ _
    rw [EdgeOrientation.mem_iff]
    simp [original,index]
  · change b = e.1 ↔ _
    simp [original,index]
  · simp [code,codeAdj,mark,original,index]

set_option linter.unusedTactic false in
/-- Exactly three neighbors of a chosen mark; no possible other code
vertices are included. -/
def markStarEquiv (e : EdgeSlot S) :
    ULift.{v} (Fin 3) ≃ (code S).neighborSet (mark S e) := by
  let f (i : ULift.{v} (Fin 3)) : (code S).neighborSet (mark S e) :=
    if i.down.val = 0 then
      ⟨original S (left e.2),(mark_neighbors S e _).mpr (Or.inl rfl)⟩
    else if i.down.val = 1 then
      ⟨original S (right e.2),(mark_neighbors S e _).mpr (Or.inr (Or.inl rfl))⟩
    else
      ⟨index S e.1,(mark_neighbors S e _).mpr (Or.inr (Or.inr rfl))⟩
  have hleft : original S (left e.2) ≠ original S (right e.2) :=
    fun h => EdgeOrientation.ne _ (Sum.inl.inj h)
  refine Equiv.ofBijective f ⟨?_,?_⟩
  · rintro ⟨i⟩ ⟨j⟩ h
    fin_cases i <;> fin_cases j <;> try rfl
    all_goals
      have he := congrArg (fun y : (code S).neighborSet (mark S e) => y.val) h
      simp [f,original,index] at he <;>
        first | exact (EdgeOrientation.ne _ he).elim
              | exact (EdgeOrientation.ne _ he.symm).elim
  · rintro ⟨y,hy⟩
    rcases (mark_neighbors S e y).mp hy with rfl | rfl | rfl
    · exact ⟨⟨0⟩,rfl⟩
    · exact ⟨⟨1⟩,rfl⟩
    · exact ⟨⟨2⟩,rfl⟩

theorem mark_valency (e : EdgeSlot S) : valency (code S) (mark S e) = 3 := by
  rw [valency,← Cardinal.mk_congr (markStarEquiv S e)]
  simp

#print axioms original_valency
#print axioms mark_valency

def indexStarEquiv (b : B) : (code S).neighborSet (index S b) ≃ (S.piece b).edgeSet where
  toFun
    | ⟨.inl _,h⟩ => False.elim h
    | ⟨.inr (.inl _),h⟩ => False.elim h
    | ⟨.inr (.inr e),h⟩ => (show b = e.1 from h).symm ▸ e.2
  invFun := fun e => ⟨mark S ⟨b,e⟩,rfl⟩
  left_inv := by
    rintro ⟨(x|(a|⟨i,e⟩)),h⟩
    · exact h.elim
    · exact h.elim
    · change b = i at h
      subst i
      rfl
  right_inv := fun _ => rfl

theorem index_valency (b : B) : valency (code S) (index S b) = Cardinal.mk (S.piece b).edgeSet :=
  Cardinal.mk_congr (indexStarEquiv S b)

/-- Every edge of a piece has its two endpoints in that actual piece. -/
def pieceEdgeToMembers (b : B) : (S.piece b).edgeSet ↪ Sym2 (S.members b) where
  toFun e := s(⟨left e,(S.supported (adjacent e)).1⟩,⟨right e,(S.supported (adjacent e)).2⟩)
  inj' := by
    intro e f h
    have hh := congrArg (Sym2.map (fun x : S.members b => x.val)) h
    apply Subtype.ext
    exact (represent e).trans (hh.trans (represent f).symm)

theorem pieceEdge_lt_of_members {κ : Cardinal.{v}} (hκ : ℵ₀ < κ) {b : B}
    (hB : Cardinal.mk (S.members b) < κ) : Cardinal.mk (S.piece b).edgeSet < κ := by
  let m := max (Cardinal.mk (S.members b)) ℵ₀
  have hm : m < κ := max_lt hB hκ
  apply lt_of_le_of_lt _ hm
  calc
    _ ≤ Cardinal.mk (Sym2 (S.members b)) := Cardinal.mk_le_of_injective (pieceEdgeToMembers S b).injective
    _ ≤ Cardinal.mk (S.members b × S.members b) := Cardinal.mk_le_of_surjective Sym2.mk_surjective
    _ = Cardinal.mk (S.members b) * Cardinal.mk (S.members b) := by rw [Cardinal.mk_prod,Cardinal.lift_id]
    _ ≤ m*m := mul_le_mul' (le_max_left _ _) (le_max_left _ _)
    _ = m := Cardinal.mul_eq_self (le_max_right _ _)

theorem mk_code_le {κ : Cardinal.{v}} (hκ : ℵ₀ ≤ κ) (hS : CycleFree S.incidence)
    (hV : Cardinal.mk V ≤ κ) (hB : Cardinal.mk B ≤ κ) : Cardinal.mk (CodeVertex S) ≤ κ := by
  have hSlot : Cardinal.mk (EdgeSlot S) ≤ κ := calc
    _ ≤ Cardinal.mk S.graph.edgeSet := Cardinal.mk_le_of_injective (slotEdge_injective S hS)
    _ ≤ Cardinal.mk (Sym2 V) := Cardinal.mk_subtype_le _
    _ ≤ Cardinal.mk (V × V) := Cardinal.mk_le_of_surjective Sym2.mk_surjective
    _ = Cardinal.mk V * Cardinal.mk V := by rw [Cardinal.mk_prod,Cardinal.lift_id]
    _ ≤ κ*κ := mul_le_mul' hV hV
    _ = κ := Cardinal.mul_eq_self hκ
  rw [Cardinal.mk_sum,Cardinal.lift_id,Cardinal.lift_id,Cardinal.mk_sum,Cardinal.lift_id,Cardinal.lift_id]
  exact (add_le_add hV ((add_le_add hB hSlot).trans_eq (Cardinal.add_eq_self hκ))).trans_eq
    (Cardinal.add_eq_self hκ)

theorem code_strict_degree {κ : Cardinal.{v}} (hκ : ℵ₀ < κ) (hS : CycleFree S.incidence)
    (hV : ∀ x, valency S.graph x < κ) (hB : ∀ b, Cardinal.mk (S.members b) < κ)
    (x : CodeVertex S) : valency (code S) x < κ := by
  rcases x with (x|(b|e))
  · have hEq := original_valency S hS x
    let m := max (valency S.graph x) ℵ₀
    have hm : m < κ := max_lt (hV x) hκ
    exact hEq.trans_lt (((add_le_add (le_max_left _ _) (le_max_left _ _)).trans_eq
      (Cardinal.add_eq_self (le_max_right _ _))).trans_lt hm)
  · exact (index_valency S b).trans_lt (pieceEdge_lt_of_members S hκ (hB b))
  · exact (mark_valency S e).trans_lt ((Cardinal.natCast_lt_aleph0 (n := 3)).trans hκ)

theorem own_mark_is_witness (hS : CycleFree S.incidence) (e : EdgeSlot S) :
    Witness (code S) (mark S e) (index S e.1) (original S (left e.2)) (original S (right e.2)) :=
  ⟨mark_valency S e, SimpleGraph.iSup_adj.mpr ⟨e.1,adjacent e.2⟩,
    id,id,by simp [original,index],by simp [original,index],
    mark_neighbors S e,original_EndOK S hS _,original_EndOK S hS _⟩

variable {W : Type v} {H : SimpleGraph W}

theorem EndOK.of_valency_eq {F : SimpleGraph V} {x : V} {y : W}
    (h : EndOK F x) (he : valency F x = valency H y) : EndOK H y := by
  simpa only [EndOK,← he] using h

theorem Witness.map {F : SimpleGraph V} (f : F ↪g H) (hf : PreservesValency F H f)
    {q b x y : V} (h : Witness F q b x y) :
    Witness H (f q) (f b) (f x) (f y) := by
  refine ⟨(hf q).symm.trans h.three, f.toHom.map_adj h.edge,
    fun h' => h.notLeft (f.map_adj_iff.mp h'),fun h' => h.notRight (f.map_adj_iff.mp h'),
    f.injective.ne h.left_ne,f.injective.ne h.right_ne,?_,
    h.leftOK.of_valency_eq (hf x),h.rightOK.of_valency_eq (hf y)⟩
  intro z
  constructor
  · intro hZ
    let _ : Finite (F.neighborSet q) := Cardinal.mk_lt_aleph0_iff.mp
      (h.three.trans_lt (Cardinal.natCast_lt_aleph0 (n := 3)))
    have hw := fillsStar_of_finite F H f.toHom f.injective hf q
    change z ∈ H.neighborSet (f.toHom q) at hZ
    rw [← hw] at hZ
    obtain ⟨a,ha,rfl⟩ := hZ
    rcases (h.neighborhood a).mp ha with rfl | rfl | rfl <;> simp
  · rintro (rfl|rfl|rfl)
    · exact f.toHom.map_adj ((h.neighborhood x).mpr (Or.inl rfl))
    · exact f.toHom.map_adj ((h.neighborhood y).mpr (Or.inr (Or.inl rfl)))
    · exact f.toHom.map_adj ((h.neighborhood b).mpr (Or.inr (Or.inr rfl)))

theorem map_piece_edge (hS : CycleFree S.incidence)
    (f : code S ↪g H) (hf : PreservesValency (code S) H f)
    {b : B} {x y : V} (h : (S.piece b).Adj x y) :
    (piece H (f (index S b))).Adj (f (original S x)) (f (original S y)) := by
  let e : EdgeSlot S := ⟨b,midpoint h⟩
  have hE : s(x,y) = s(left e.2,right e.2) := represent e.2
  have hw := (own_mark_is_witness S hS e).map f hf
  rcases Sym2.eq_iff.mp hE with ⟨hl,hr⟩ | ⟨hl,hr⟩
  · exact ⟨f (mark S e), by rw [hl,hr]; exact hw⟩
  · exact ⟨f (mark S e), by rw [hl,hr]; exact hw.swap⟩

#print axioms mk_code_le
#print axioms code_strict_degree
#print axioms Witness.map

/-- A connected nontrivial ordinary block has no extra isolated
members. This is exactly what the endpoint-only decoder needs. -/
def NonisolatedMembers : Prop := ∀ b x, x ∈ S.members b → ∃ y, (S.piece b).Adj x y

theorem piece_induced (hS : CycleFree S.incidence) {b : B} {x y : V}
    (hx : x ∈ S.members b) (hy : y ∈ S.members b) (h : S.graph.Adj x y) :
    (S.piece b).Adj x y := by
  obtain ⟨c,hc⟩ := SimpleGraph.iSup_adj.mp h
  obtain ⟨hcx,hcy⟩ := S.supported hc
  let p : S.incidence.Walk (.inl x) (.inl y) :=
    Walk.cons (S.pointPiece hx) (Walk.cons (S.pointPiece hy).symm .nil)
  let q : S.incidence.Walk (.inl x) (.inl y) :=
    Walk.cons (S.pointPiece hcx) (Walk.cons (S.pointPiece hcy).symm .nil)
  have hp : p.IsPath := by
    change (Walk.cons (S.pointPiece hx) (Walk.cons (S.pointPiece hy).symm .nil)).IsPath
    simp [SimpleGraph.Walk.isPath_def,h.ne]
  have hq : q.IsPath := by
    change (Walk.cons (S.pointPiece hcx) (Walk.cons (S.pointPiece hcy).symm .nil)).IsPath
    simp [SimpleGraph.Walk.isPath_def,h.ne]
  have hbc : b = c := Sum.inr.inj (congrArg Walk.snd (hS.unique_walk_path p q hp hq))
  exact hbc.symm ▸ hc

def codeMap (hS : CycleFree S.incidence) (hMem : NonisolatedMembers S)
    (f : code S ↪g H) (hf : PreservesValency (code S) H f) : S.Map (decoded H) where
  point := ⟨fun x => f (original S x), fun _ _ h => Sum.inl.inj (f.injective h)⟩
  tag := ⟨fun b => f (index S b), fun _ _ h => Sum.inl.inj (Sum.inr.inj (f.injective h))⟩
  mapMem := by
    intro b x hx
    obtain ⟨y,hy⟩ := hMem b x hx
    exact ⟨f (original S y),map_piece_edge S hS f hf hy⟩
  mapEdge := map_piece_edge S hS f hf
  reflectEdge := by
    intro b x y hx hy h
    obtain ⟨q,hq⟩ := h
    exact piece_induced S hS hx hy (f.map_adj_iff.mp hq.edge)

theorem actualWitnesses_le_at_finite (hS : CycleFree S.incidence)
    (f : code S ↪g H) (hf : PreservesValency (code S) H f)
    (x : V) (hd : valency S.graph x < ℵ₀) :
    Cardinal.mk (actualWitnesses H (f (original S x))) ≤ valency S.graph x := by
  classical
  let fromIncident (e : IncidentSlot S x) := f (mark S e.val)
  have hSx : actualWitnesses H (f (original S x)) ⊆ Set.range fromIncident := by
    rintro q ⟨b,y,h⟩
    have hD : valency (code S) (original S x) < ℵ₀ := by
      rw [original_valency S hS]
      exact Cardinal.add_lt_aleph0 hd hd
    let _ : Finite ((code S).neighborSet (original S x)) := Cardinal.mk_lt_aleph0_iff.mp hD
    have he := fillsStar_of_finite (code S) H f.toHom f.injective hf (original S x)
    have hA : q ∈ H.neighborSet (f.toHom (original S x)) := h.adj_left
    rw [← he] at hA
    obtain ⟨a,ha,hq⟩ := hA
    rcases a with (z|(c|e))
    · have hQ : EndOK H (f.toHom (original S z)) :=
        (original_EndOK S hS z).of_valency_eq (hf _)
      exact (hQ.not_three (hq.symm ▸ h.three)).elim
    · exact ha.elim
    · exact ⟨⟨e,ha⟩,hq⟩
  have hSize := Cardinal.mk_congr ((incidentSlotEquiv S hS x).trans (S.graph.incidenceSetEquivNeighborSet x))
  exact (Cardinal.mk_subtype_le_of_subset hSx).trans (Cardinal.mk_range_le.trans_eq hSize)

theorem packet_le_original (hS : CycleFree S.incidence)
    (f : code S ↪g H) (hf : PreservesValency (code S) H f) (x : V) :
    Cardinal.mk ((decoded H).DegreePacket (f (original S x))) ≤ valency S.graph x := by
  classical
  by_cases hd : ℵ₀ ≤ valency S.graph x
  · have he : valency H (f (original S x)) = valency S.graph x :=
      (hf _).symm.trans ((original_valency S hS x).trans (Cardinal.add_eq_self hd))
    exact (packet_le_ambient H _).trans_eq he
  · exact (packet_le_witness_count H _).trans (actualWitnesses_le_at_finite S hS f hf x (lt_of_not_ge hd))

theorem unfolded_decoder_receives (hS : CycleFree S.incidence)
    (hInc : S.incidence.Preconnected) (hGraph : S.graph.Preconnected)
    (hTwo : DiameterTwo S) (hMem : NonisolatedMembers S) (start : V)
    (f : code S ↪g H) (hf : PreservesValency (code S) H f) :
    ∃ k : S.graph ↪g Unfold.allStartGraph (decoded H),
      PreservesEDist S.graph (Unfold.allStartGraph (decoded H)) k ∧
      PreservesValency S.graph (Unfold.allStartGraph (decoded H)) k :=
  Unfold.allStart_embedding (decoded H) (codeMap S hS hMem f hf) hInc hS start hGraph hTwo
    (packet_le_original S hS f hf)

#print axioms actualWitnesses_le_at_finite
#print axioms unfolded_decoder_receives

theorem nonisolated_of_two_members (hTwo : DiameterTwo S)
    (hB : ∀ b, ∃ x ∈ S.members b, ∃ y ∈ S.members b, x ≠ y) :
    NonisolatedMembers S := by
  intro b x hx
  obtain ⟨z,hz,w,hw,hzw⟩ := hB b
  have hy : ∃ y ∈ S.members b, x ≠ y := by
    by_cases h : x = z
    · exact ⟨w,hw,h.trans_ne hzw⟩
    · exact ⟨z,hz,h⟩
  obtain ⟨y,hy,hne⟩ := hy
  have hr := SimpleGraph.reachable_of_edist_ne_top
    ((hTwo b x y hx hy).trans_lt (lt_top_iff_ne_top.mpr (ENat.natCast_ne_top 2)) |>.ne)
  obtain ⟨p⟩ := hr
  exact ⟨p.snd,p.adj_snd (Walk.not_nil_of_ne hne)⟩

theorem incidence_preconnected (hG : S.graph.Preconnected)
    (hB : ∀ b, (S.members b).Nonempty) : S.incidence.Preconnected := by
  have path {x y : V} (p : S.graph.Walk x y) :
      S.incidence.Reachable (.inl x) (.inl y) := by
    induction p with
    | nil => exact .rfl
    | @cons x y z h p ih =>
      obtain ⟨b,hb⟩ := SimpleGraph.iSup_adj.mp h
      obtain ⟨hx,hy⟩ := S.supported hb
      exact ((S.pointPiece hx).reachable.trans (S.pointPiece hy).symm.reachable).trans ih
  have connectPoints (x y : V) := (hG x y).elim fun p => path p
  rintro (x|b) (y|c)
  · exact connectPoints x y
  · obtain ⟨z,hz⟩ := hB c
    exact (connectPoints x z).trans (S.pointPiece hz).reachable
  · obtain ⟨z,hz⟩ := hB b
    exact (S.pointPiece hz).symm.reachable.trans (connectPoints z y)
  · obtain ⟨z,hz⟩ := hB b
    obtain ⟨w,hw⟩ := hB c
    exact ((S.pointPiece hz).symm.reachable.trans (connectPoints z w)).trans (S.pointPiece hw).reachable

theorem mk_tags_le {κ : Cardinal.{v}} (hκ : ℵ₀ ≤ κ) (hV : Cardinal.mk V ≤ κ)
    (hS : CycleFree S.incidence) (hM : NonisolatedMembers S)
    (hN : ∀ b, (S.members b).Nonempty) : Cardinal.mk B ≤ κ := by
  classical
  have hEks (b : B) : Nonempty ((S.piece b).edgeSet) := by
    obtain ⟨x,hx⟩ := hN b
    obtain ⟨y,hy⟩ := hM b x hx
    exact ⟨midpoint hy⟩
  let f (b : B) : EdgeSlot S := ⟨b,Classical.choice (hEks b)⟩
  calc
    _ ≤ Cardinal.mk (EdgeSlot S) := Cardinal.mk_le_of_injective (f := f) (fun _ _ h => congrArg Sigma.fst h)
    _ ≤ Cardinal.mk S.graph.edgeSet := Cardinal.mk_le_of_injective (slotEdge_injective S hS)
    _ ≤ Cardinal.mk (Sym2 V) := Cardinal.mk_subtype_le _
    _ ≤ Cardinal.mk (V × V) := Cardinal.mk_le_of_surjective Sym2.mk_surjective
    _ = Cardinal.mk V * Cardinal.mk V := by rw [Cardinal.mk_prod,Cardinal.lift_id]
    _ ≤ κ*κ := mul_le_mul' hV hV
    _ = κ := Cardinal.mul_eq_self hκ

def decodedHost {κ : Cardinal.{v}} (hκ : ℵ₀ ≤ κ) (H : CappedGraph κ) : CappedGraph κ := by
  let T := decoded H.val.graph
  let D := Unfold.allStartGraph T
  have hD := Unfold.allStart_size T hκ H.val.cardVertsLe H.val.cardVertsLe
  let e := GraphCode.normalIso D hD
  refine ⟨GraphCode.ofGraph D hD,fun x => ?_⟩
  exact (valency_iso e.symm x).trans_lt
    (Unfold.allStart_strict_cap T κ (fun y => (packet_le_ambient H.val.graph y).trans_lt (H.property y))
      (e.symm x))

/-- A block presentation with small genuine pieces. The only remaining
topology input is identifying the ordinary maximal-block decomposition
of a graph with such a presentation. -/
structure Presentation (G : SimpleGraph V) (κ : Cardinal.{v}) : Prop where
  union_eq : S.graph = G
  acyclic : CycleFree S.incidence
  piecesSmall : ∀ b, Cardinal.mk (S.members b) < κ
  piecesTwoPoints : ∀ b, ∃ x ∈ S.members b, ∃ y ∈ S.members b, x ≠ y
  metricTwo : DiameterTwo S

abbrev PresentedSparseBase (κ : Cardinal.{v}) :=
  {G : CappedGraph κ // Cardinal.mk G.val.verts = κ ∧ G.val.graph.Connected ∧
    ∃ (B : Type v) (S : System G.val.verts B), Presentation S G.val.graph κ}

/-- The complete external metric host transformation before the final
uniform subdivision, for guests supplied with their block presentation.
It consumes the actual input valency-cover budget and loses no factor. -/
theorem sparse_presented_metric_upper {κ q : Cardinal.{v}} (hκ : ℵ₀ < κ)
    (hCover : CofinalAt (fun (G H : CappedGraph κ) => UnrootedValMode false G.val H.val) q) :
    CofinalAt (fun (G : PresentedSparseBase κ) (H : CappedGraph κ) =>
      UnrootedValMode true G.val.val H.val) q := by
  classical
  obtain ⟨F,hF,hCov⟩ := hCover
  refine ⟨decodedHost hκ.le '' F,Cardinal.mk_image_le.trans hF,fun G => ?_⟩
  obtain ⟨B,S,hS⟩ := G.property.2.2
  have hG : S.graph.Connected := hS.union_eq.symm ▸ G.property.2.1
  have hMem : NonisolatedMembers S := nonisolated_of_two_members S hS.metricTwo hS.piecesTwoPoints
  have hN (b : B) : (S.members b).Nonempty := by
    obtain ⟨x,hx,_⟩ := hS.piecesTwoPoints b
    exact ⟨x,hx⟩
  have hB := mk_tags_le S hκ.le G.val.val.cardVertsLe hS.acyclic hMem hN
  have hd (x : G.val.val.verts) : valency S.graph x < κ := hS.union_eq.symm ▸ G.val.property x
  have hCard := mk_code_le S hκ.le hS.acyclic G.val.val.cardVertsLe hB
  let C : CappedGraph κ := ⟨GraphCode.ofGraph (code S) hCard,fun x =>
    (valency_iso (GraphCode.normalIso (code S) hCard).symm x).trans_lt
      (code_strict_degree S hκ hS.acyclic hd hS.piecesSmall
        ((GraphCode.normalIso (code S) hCard).symm x))⟩
  obtain ⟨H,hH,f,hf,_⟩ := hCov C
  let i := GraphCode.normalIso (code S) hCard
  let f0 := f.comp i.toEmbedding
  have hF0 : PreservesValency (code S) H.val.graph f0 := fun x =>
    (valency_iso i x).trans (hf (i x))
  let x0 := Classical.choice hG.nonempty
  obtain ⟨g,hgD,hgV⟩ := unfolded_decoder_receives S hS.acyclic (incidence_preconnected S hG.preconnected hN)
    hG.preconnected hS.metricTwo hMem x0 f0 hF0
  let T := decoded H.val.graph
  let hT := Unfold.allStart_size T hκ.le H.val.cardVertsLe H.val.cardVertsLe
  let j := GraphCode.normalIso (Unfold.allStartGraph T) hT
  have hR : UnrootedValMode true (⟨G.val.val.verts,S.graph⟩ : GraphCode κ) (decodedHost hκ.le H).val :=
    ⟨j.toEmbedding.comp g,fun x => (hgV x).trans (valency_iso j (g x)),
      fun _ x y => (preservesEDist_of_iso j (g x) (g y)).trans (hgD x y)⟩
  rw [hS.union_eq] at hR
  exact ⟨decodedHost hκ.le H,⟨H,hH,rfl⟩,hR⟩

#print axioms sparse_presented_metric_upper

/-- Final uniform subdivision adds no host-family factor to the metric
upper. The parameter L is n+2, and κ may be any uncountable cardinal. -/
theorem sparse_presented_subdivision_metric_upper {κ q : Cardinal.{v}} (hκ : ℵ₀ < κ)
    (n : ℕ)
    (hCover : CofinalAt (fun (G H : CappedGraph κ) => UnrootedValMode false G.val H.val) q) :
    CofinalAt (fun (G : PresentedSparseBase κ) (H : CappedGraph κ) =>
      UnrootedValMode true (subdivideGraphCode hκ.le n G.val.val) H.val) q := by
  refine cofinalAt_of_coding id (subdivideCappedGraph hκ.le n) ?_ q
    (sparse_presented_metric_upper hκ hCover)
  intro G H h
  obtain ⟨f,hv,hd⟩ := h
  obtain ⟨g,hgv,hgd⟩ := metricValency_to_subdivision hκ.le n
    (G := G.val.val) (H := H.val) ⟨f,hv,hd rfl⟩
  exact ⟨g,hgv,fun _ => hgd⟩

#print axioms sparse_presented_subdivision_metric_upper




end
end IU.Root.BlockIncidence.WitnessDecoder
