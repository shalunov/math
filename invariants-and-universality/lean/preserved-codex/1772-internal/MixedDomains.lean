import MixedValues

/-! Relabeling arbitrary internal vertices, without requiring a ground
vertex set. A zero weight leaves an isolated unused slot in the matrix. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 1800000
noncomputable section
universe u
namespace MixedBV.Internal
open Set Cardinal Ordinal Order EastonGround EastonBV EastonBV.Name SparseSpectrum
variable {P : Type u} [Preorder P] {J K : Type u} {r : Cardinal.{u}}
local notation "B" => PosetRO P
local notation "N" => Name B
local notation "V" => DeltaCount.Stage r
local notation "L" => (ordLabel r.ord)
local notation "M" => BooleanSimpleGraph B V
variable {c d : PosetRO P}

variable {U T : Name (PosetRO P)}

structure SimpleOn (d : B) (U E : N) : Prop where
  symm : ∀ x y : N, let b := d ⊓ mem x U ⊓ mem y U
                    b ⊓ mem (pair x y) E = b ⊓ mem (pair y x) E
  irref : ∀ x : N, d ⊓ mem x U ⊓ mem (pair x x) E = ⊥

structure Graph (P : Type u) [Preorder P] (r : Cardinal.{u}) where
  zone : PosetRO P
  vertices : Name (PosetRO P)
  edges : Name (PosetRO P)
  pts : ListOn (DeltaCount.Stage r) zone vertices
  mat : BooleanSimpleGraph (PosetRO P) (DeltaCount.Stage r)
  read : ∀ i j, mat.bit i j = pts.live i ⊓ pts.live j ⊓ mem (pair (pts.val i) (pts.val j)) edges

def present (e : ListOn V d U) (s : SimpleOn d U T) : Graph P r where
  zone := d
  vertices := U
  edges := T
  pts := e
  mat := {
    bit := fun i j => e.live i ⊓ e.live j ⊓ mem (pair (e.val i) (e.val j)) T
    symm := by
      intro i j
      rw [inf_comm (e.live j) (e.live i)]
      exact Plain.subcontext (le_inf (inf_le_left.trans (le_inf (e.bound i) (e.member i)))
        (inf_le_right.trans (e.member j))) (s.symm (e.val i) (e.val j))
    loopless := fun i => bot_unique ((inf_le_inf (inf_le_left.trans
      (le_inf (e.bound i) (e.member i))) le_rfl).trans (s.irref _).le) }
  read _ _ := rfl

def full (G : M) : Graph P r where
  zone := ⊤
  vertices := check (ProofRoster V L)
  edges := G.readGraph L
  pts := checkedList L (ordLabel_inj _) ⊤
  mat := G
  read := by
    intro i j
    change _ = (⊤ : B) ⊓ ⊤ ⊓ mem (pair (check (L i)) (check (L j))) (G.readGraph L)
    rw [top_inf_eq,top_inf_eq,BooleanSimpleGraph.readGraph,ground_graphMatrix_read L (ordLabel_inj _)]

theorem Graph.left (G : Graph P r) (i j : V) : G.mat.bit i j ≤ G.pts.live i := by
  rw [G.read]
  exact inf_le_left.trans inf_le_left

theorem Graph.right (G : Graph P r) (i j : V) : G.mat.bit i j ≤ G.pts.live j :=
  (G.mat.symm i j).trans_le (G.left j i)

/-- The readback includes noncanonical names for the two endpoints. -/
theorem Graph.arbitrary (G : Graph P r) (x y : N) :
    G.zone ⊓ mem x G.vertices ⊓ (G.zone ⊓ mem y G.vertices) ⊓ mem (pair x y) G.edges =
      ⨆ i, ⨆ j, G.mat.bit i j ⊓ beq x (G.pts.val i) ⊓ beq y (G.pts.val j) := by
  rw [G.pts.exactMem,G.pts.exactMem,iSup_inf_eq,iSup_inf_eq]
  apply iSup_congr
  intro i
  rw [inf_iSup_eq,iSup_inf_eq]
  apply iSup_congr
  intro j
  rw [G.read]
  apply le_antisymm
  · have e : G.pts.live i ⊓ beq x (G.pts.val i) ⊓ (G.pts.live j ⊓ beq y (G.pts.val j))
        ≤ beq (pair x y) (pair (G.pts.val i) (G.pts.val j)) :=
      pair_congr (inf_le_left.trans inf_le_right) (inf_le_right.trans inf_le_right)
    exact le_inf (le_inf (le_inf (inf_le_left.trans (le_inf (inf_le_left.trans inf_le_left)
        (inf_le_right.trans inf_le_left))) ((inf_le_inf e le_rfl).trans (mem_congr_item _ _ _)))
        (inf_le_left.trans (inf_le_left.trans inf_le_right)))
      (inf_le_left.trans (inf_le_right.trans inf_le_right))
  · refine le_inf (le_inf (le_inf ?_ (inf_le_left.trans inf_le_right))
      (le_inf ?_ inf_le_right)) ?_
    · exact inf_le_left.trans (inf_le_left.trans (inf_le_left.trans inf_le_left))
    · exact inf_le_left.trans (inf_le_left.trans (inf_le_left.trans inf_le_right))
    · exact (le_inf (pair_congr (inf_le_left.trans (inf_le_right.trans (beq_symm _ _).le))
        (inf_le_right.trans (beq_symm _ _).le))
        (inf_le_left.trans (inf_le_left.trans inf_le_right))).trans (mem_congr_item _ _ _)

structure Family (r : Cardinal.{u}) (J : Type u) (d : B) where
  domain : N
  relation : N
  idx : ListOn J d domain
  values : J → Graph P r
  atValue : ∀ j, idx.live j ≤ (values j).zone
  law : FunctionOn d domain relation
  read : ∀ j, idx.live j ≤ mem (pair (idx.val j)
    (pair (values j).vertices (values j).edges)) relation

def bundle (e : ListOn J d U) (H : J → Graph P r) (h : ∀ j, e.live j ≤ (H j).zone) :
    Family r J d :=
  ⟨U,e.pack (fun j => pair (H j).vertices (H j).edges),e,H,h,
    e.functionOn (fun j => (H j).vertices) (fun j => (H j).edges),
    fun j => by
      rw [e.read]
      exact le_iSup_of_le j (by simp only [beq_refl,inf_top_eq,le_refl])⟩

/-- Start with a family relation itself. The size and graph requirements
are tested on arbitrary names on their actual domain events. -/
theorem family_of_relation (e : ListOn J d U)
    (h : FunctionOn d U T)
    (shape : ∀ x v g : N, let b := d ⊓ mem x U ⊓ mem (pair x (pair v g)) T
           SimpleOn b v g ∧ ∃ R, Injection b v R L) :
    ∃ F : Family r J d, F.domain = U ∧ F.relation = T := by
  obtain ⟨v,g,hv,_⟩ := h.normalize e
  let b (i : J) := d ⊓ mem (e.val i) U ⊓ mem (pair (e.val i) (pair (v i) (g i))) T
  have hb (i : J) : e.live i ≤ b i := le_inf (le_inf (e.bound i) (e.member i)) (hv i)
  have data (i : J) : SimpleOn (b i) (v i) (g i) ∧ Nonempty (ListOn V (b i) (v i)) :=
    ⟨(shape _ _ _).1,(size_iff _ _ L (ordLabel_inj _)).mp (shape _ _ _).2⟩
  let H (i : J) := present (Classical.choice (data i).2) (data i).1
  exact ⟨⟨U,T,e,H,hb,h,hv⟩,rfl,rfl⟩

theorem Family.lookup (F : Family r J d) (i : J) (z : N) :
    F.idx.live i ⊓ mem (pair (F.idx.val i) z) F.relation =
    F.idx.live i ⊓ beq z (pair (F.values i).vertices (F.values i).edges) := by
  have h := le_inf (F.idx.bound i) (F.idx.member i)
  apply le_antisymm
  · exact le_inf inf_le_left ((le_inf (inf_le_inf h le_rfl)
      (inf_le_left.trans (F.read i))).trans (F.law.single _ _ _))
  · have k : (⊤ : B) ≤ beq (F.idx.val i) (F.idx.val i) := (beq_refl _).ge
    exact le_inf inf_le_left ((le_inf (pair_congr (le_top.trans k)
      (inf_le_right.trans (beq_symm _ _).le)) (inf_le_left.trans (F.read i))).trans
      (mem_congr_item _ _ _))

end MixedBV.Internal
end
