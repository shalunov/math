import MixedDomains

/-! The five printed tests. In a partial listing, every edge forces both
of its endpoints to be present. Domain, cap and walk tests therefore
ignore empty slots. The diameter-three guest requires a full listing. -/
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

inductive Mode (r : Cardinal.{u}) where
  | unrestricted
  | ordinary (l : Levels r)
  | valency (l : Levels r)
  | bipartite (l : Levels r)
  | forest (l : Levels r)

namespace Mode

def val : Mode r → Prop
  | .unrestricted | .ordinary _ => False
  | _ => True

def iso : Mode r → Prop
  | .forest _ => True
  | _ => False

def exactSize : Mode r → Prop
  | .bipartite _ => True
  | _ => False

def accepts (m : Mode r) (host : Bool) (G : M) (a : B) : Prop :=
  match m with
  | .unrestricted => True
  | .ordinary l | .valency l => Capped l G
  | .bipartite l => if host then True else Capped l G ∧ Bip.Test G a
  | .forest l => Capped l G ∧ Wood.Acyclic G ⊤

def checked (m : Mode r) (host : Bool) (X : N) (a : B) : Prop :=
  match m with
  | .unrestricted => GraphAt L a X
  | .ordinary l | .valency l => CapName l X a
  | .bipartite l => if host then GraphAt L a X else Bip.Guest l X a
  | .forest l => Wood.ForestAt l X a

def agrees (X : N) (G : M) (a : B) : Prop :=
  ∀ x y, a ⊓ G.bit x y = a ⊓ mem (pair (check (L x)) (check (L y))) X

theorem agrees.read (G : M) (a : B) : agrees (G.readGraph L) G a := by
  intro x y
  rw [BooleanSimpleGraph.readGraph,ground_graphMatrix_read L (ordLabel_inj _)]

theorem agrees.sub {G : M} {X : N} (h : agrees X G d) (e : c ≤ d) : agrees X G c :=
  fun x y => Plain.subcontext e (h x y)

theorem accepts.read {m : Mode r} {host : Bool} {G : M}
    (h : m.accepts host G c) : m.checked host (G.readGraph L) c := by
  have g := graph_actual (ordLabel_inj r.ord) G
  have hc : GraphAt L c (G.readGraph L) :=
    ⟨le_top.trans g.dom,fun x y => Plain.subcontext le_top (g.symm x y),fun x =>
      bot_unique ((inf_le_inf le_top le_rfl).trans (g.loopless x).le)⟩
  have e := agrees.read G c
  cases m with
  | unrestricted => exact hc
  | ordinary l | valency l => exact ⟨hc,G,h,e⟩
  | bipartite l =>
    cases host
    · change Capped l G ∧ Bip.Test G c at h
      exact ⟨hc,G,h.1,e,h.2⟩
    · exact hc
  | forest l =>
    change Capped l G ∧ Wood.Acyclic G ⊤ at h
    exact ⟨hc,G,h.1,Wood.acyclic_sub h.2 le_top (fun _ _ => inf_le_right),e⟩

theorem normal {m : Mode r} {host : Bool} {X : N}
    (h : m.checked host X c) : ∃ G : M, m.accepts host G c ∧ agrees X G c := by
  have plain (hx : GraphAt L c X) : ∃ G : M, True ∧ agrees X G c := by
    obtain ⟨G,_,e⟩ := normalizeActualGraph_in_context L X c hx.dom hx.symm hx.loopless
    exact ⟨G,trivial,fun x y => by rw [e,inf_left_idem]⟩
  cases m with
  | unrestricted => exact plain h
  | ordinary l | valency l =>
    change CapName l X c at h
    exact h.2
  | bipartite l =>
    cases host
    · change Bip.Guest l X c at h
      obtain ⟨_,G,hg,e,t⟩ := h
      exact ⟨G,⟨hg,t⟩,e⟩
    · exact plain h
  | forest l =>
    change Wood.ForestAt l X c at h
    obtain ⟨G,hg,a,e⟩ := h.normal
    exact ⟨G,⟨hg,a⟩,fun x y => by rw [e,inf_left_idem]⟩

theorem host_change (m : Mode r) {G : M} (h : m.accepts true G c) (a : B) :
    m.accepts true G a := by cases m <;> exact h

def checksMap (m : Mode r) (a : B) (X Y E : N) : Prop :=
  EmbeddingAt L a X Y E ∧ (m.val → ValEmbeddingAt L a X Y E) ∧
    (m.iso → Wood.IsoAt r a X Y E)

structure Preserves (m : Mode r) (a : B) (G H : M) (f : V → V → B) : Prop where
  unique : ∀ x i j, i ≠ j → a ⊓ f x i ⊓ f x j = ⊥
  inj : ∀ x y i, x ≠ y → a ⊓ f x i ⊓ f y i = ⊥
  signs : ∀ x y i j, a ⊓ f x i ⊓ f y j ⊓ G.bit x y = a ⊓ f x i ⊓ f y j ⊓ H.bit i j
  reverse : m.val → ∀ x i, ReverseNeighbors (a ⊓ f x i) G H x i
  paths : m.iso → ∀ x y i j n, let b := a ⊓ f x i ⊓ f y j
                b ⊓ Wood.nearBy G.bit n x y = b ⊓ Wood.nearBy H.bit n i j

def sends (m : Mode r) (a : B) (G H : M) (f : V → V → B) : Prop :=
  (∀ x, a ≤ ⨆ i, f x i) ∧ m.Preserves a G H f

variable {G H : BooleanSimpleGraph (PosetRO P) (DeltaCount.Stage r)}
  {X Y E : Name (PosetRO P)} {m : Mode r} {f : DeltaCount.Stage r → DeltaCount.Stage r → PosetRO P}

theorem sends.map (h : m.sends c G H f) : MapAt c G H f :=
  ⟨h.1,h.2.unique,h.2.inj,h.2.signs⟩

theorem map_unrestricted (h : MapAt c G H f) : unrestricted.sends c G H f :=
  ⟨h.total,h.unique,h.inj,h.signs,fun z => False.elim z,fun z => False.elim z⟩

theorem from_names (gx : agrees X G c) (gy : agrees Y H c)
    (e : m.checksMap c X Y E) :
    m.sends c G H (fun x i => assignedPairRead L E x (check (L i))) := by
  let t := e.1
  refine ⟨?_,?_,?_,?_,fun z => (ValEmbeddingAt.to_map_on (ordLabel_inj _) gx gy (e.2.1 z)).2,?_⟩
  · intro x
    refine (t.total x).trans (iSup_le fun z => ?_)
    rw [roster_at,iSup_inf_eq]
    apply iSup_le
    intro i
    have he : beq z (check (L i)) ≤ beq (check (L x)) (check (L x)) :=
      le_top.trans (beq_refl _).ge
    exact le_iSup_of_le i ((inf_le_inf (pair_congr he le_rfl) le_rfl).trans (mem_congr_item _ _ _))
  · intro x i j ne
    apply bot_unique
    apply (t.fibre x _ _).trans
    rw [check_beq,ite_eq_right (fun h => ne (ordLabel_inj _ _ _ h))]
  · intro x y i ne
    apply bot_unique
    apply (t.injective x y ne _ _).trans
    rw [beq_refl,compl_top]
  · intro x y i j
    let b := c ⊓ assignedPairRead L E x (check (L i)) ⊓ assignedPairRead L E y (check (L j))
    have hb : b ≤ c := inf_le_left.trans inf_le_left
    exact (gx.sub hb x y).trans ((t.signs _ _ _ _).trans (gy.sub hb i j).symm)
  · intro z x y i j n
    let b := c ⊓ assignedPairRead L E x (check (L i)) ⊓ assignedPairRead L E y (check (L j))
    have hb : b ≤ c := inf_le_left.trans inf_le_left
    exact (Wood.nearBy_congr (gx.sub hb) n x y).trans
      (((e.2.2 z).2 x y i j n).trans (Wood.nearBy_congr (gy.sub hb) n i j).symm)

theorem to_names (gx : agrees X G c) (gy : agrees Y H c)
    (h : m.sends c G H f) : m.checksMap c X Y (graphMatrix L f) := by
  have hv (v : m.val) : ValMapAt c G H f := ⟨h.map,h.2.reverse v⟩
  refine ⟨h.map.to_embedding (ordLabel_inj _) gx gy,
    fun v => (hv v).to_embedding (ordLabel_inj _) gx gy,?_⟩
  intro i
  have v : m.val := by cases m <;> trivial
  refine ⟨(hv v).to_embedding (ordLabel_inj _) gx gy,?_⟩
  intro x y j k n
  dsimp only
  rw [assignedPairRead,assignedPairRead,ground_graphMatrix_read L (ordLabel_inj _),
      ground_graphMatrix_read L (ordLabel_inj _)]
  have hb : c ⊓ f x j ⊓ f y k ≤ c := inf_le_left.trans inf_le_left
  exact (Wood.nearBy_congr (gx.sub hb) n x y).symm.trans
    ((h.2.paths i x y j k n).trans (Wood.nearBy_congr (gy.sub hb) n j k))

end Mode
end MixedBV.Internal
end
