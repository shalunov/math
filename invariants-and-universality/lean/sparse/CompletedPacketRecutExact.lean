module
public import PacketExitCompletionLawsExact
public import PacketRecutValencyExact

@[expose] public section
open scoped Cardinal Classical
open SimpleGraph SimpleGraph.Walk
universe u
namespace IU.Root.BlockIncidence.WholeStar.CompleteBody
open OpenMenu PacketGraft MenuGraft MenuNormalization IU.ValencyUpper OrdinaryBlocks
noncomputable section
variable {P : Palette.{u}} {κ m b : Cardinal.{u}} (A : Packet P κ m b)
abbrev closedSystem := (complete A).gluedSystem
local notation "F₀" => closedSystem A

theorem whole_glued (t : Graft.Tags (B:=B A)) : Nonseparable ((F₀).piece t) :=
  InternalSparse.SplitCompletion.nonseparable_map _ (localWhole A t.1 t.2)

theorem clears_glued (t : Graft.Tags (B:=B A)) : (F₀).members t = ((F₀).piece t).support := by
  change (complete A).pointIn t.1 '' ((complete A).localSys t.1).members t.2 =
    (((complete A).localSys t.1).piece t.2 |>.map ((complete A).pointIn t.1)).support
  rw [localClear,SimpleGraph.support_map]

theorem incidence_connected : (F₀).incidence.Preconnected := by
  have hh {x y : (complete A).Points} (p : (F₀).graph.Walk x y) :
      (F₀).incidence.Reachable (.inl x) (.inl y) := by
    induction p with
    | nil => exact Reachable.refl _
    | cons h p ih =>
      obtain ⟨t,ht⟩ := iSup_adj.mp h
      exact (((F₀).pointPiece ((F₀).supported ht).1).reachable.trans
        (((F₀).pointPiece ((F₀).supported ht).2).symm.reachable)).trans ih
  have hP (x : (complete A).Points ⊕ Graft.Tags (B:=B A)) :
      ∃ y : (complete A).Points, (F₀).incidence.Reachable x (.inl y) := by
    rcases x with x|t
    · exact ⟨x,Reachable.refl _⟩
    · obtain ⟨y,z,hy⟩ := (whole_glued A t).hasEdge
      exact ⟨y,((F₀).pointPiece ((F₀).supported hy).1).symm.reachable⟩
  intro x y
  obtain ⟨p,hp⟩ := hP x
  obtain ⟨q,hq⟩ := hP y
  exact hp.trans ((hh (connected A p q).some).trans hq.symm)

theorem laws (h₂ : 2 ≤ m) (hB : ℵ₀ ≤ b) (hb : b < κ)
    (hC : ∀ t, Cardinal.mk (A.sys.members t) ≤ m) : ConeCoding.Laws (F₀) P κ m where
  whole := whole_glued A
  clears := clears_glued A
  valency_lt := strict_cap A hB hb
  legal := by
    intro t
    have hm : IsMaximalBlock (F₀).graph ((F₀).piece t) :=
      InternalSparse.nonseparable_piece_maximal (F₀) (acyclic A) t (whole_glued A t)
    have hS := support_bound A h₂ hC _ hm
    have hP : P.allowed _ (((F₀).piece t).induce ((F₀).piece t).support) := by
      rcases t with ⟨i,t⟩
      cases i with
      | none =>
        let e := OpenReceiver.Bank.supportRename (A.sys.piece t) ((complete A).pointIn none)
        exact (P.invariant e).mp (A.palette t)
      | some w =>
        apply P.bridges (whole_glued A ⟨some w,t⟩)
        rw [← clears_glued]
        exact Cardinal.mk_image_le.trans ((Cardinal.mk_subtype_le _).trans_eq BridgePacket.base_size)
    refine ⟨hP,fun _ => hS,fun x _ => ⟨hS.trans (le_max_left _ _),?_⟩⟩
    intro hd
    exact ((Cardinal.mk_le_mk_of_subset fun _ hy => @Adj.right_mem_support _ ((F₀).piece t) _ _ hy).trans hS).trans_lt hd

def recut (h₂ : 2 ≤ m) (hm : m < b) (hB : ℵ₀ ≤ b) (hb : b < κ)
    (hC : ∀ t, Cardinal.mk (A.sys.members t) ≤ m) :
    A.Emb (A.readPacket (embed A) (embed_onto A) (incidence_connected A) (acyclic A)
      (laws A h₂ hB hb hC) hm hB) :=
  A.recut_of_valency (embed A) (embed_onto A) (incidence_connected A) (acyclic A)
    (laws A h₂ hB hb hC) hm hB (fun x _ => degree_at_old A hB x)
    (fun _ _ hx => whole_at_old_closed A (A.internal_is_protected_of_m_lt_b hm hx))

#print axioms recut
end
end IU.Root.BlockIncidence.WholeStar.CompleteBody
