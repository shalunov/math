module
public import SourceFrameExact
public import SemanticPacketsExact

@[expose] public section
open scoped Cardinal
open SimpleGraph
universe u
namespace IU.Root.BlockIncidence.PacketJoin
open PacketCut PacketSource FrameSource PacketSemantic PacketDictionary
noncomputable section

variable {V B : Type u} {S : System V B} {root : V} {hConn : S.incidence.Preconnected}

theorem source_points_nonempty (hFree : CycleFree S.incidence) (i : Key S root hConn) :
    Nonempty (points S root hConn i) := by
  rcases exact_packet_starts S root hConn hFree i.property with h|⟨x,b,h,hx,_⟩
  · exact ⟨⟨root,Or.inl (h ▸ i.property)⟩⟩
  · refine ⟨⟨x,Or.inr ?_⟩⟩
    unfold External
    rw [h]
    exact hx

theorem source_external_port_block (hFree : CycleFree S.incidence)
    (i : Key S root hConn) (x : points S root hConn i)
    (he : External S root hConn i x.val) :
    ∃! b, x ∈ (localSystem S root hConn i).members b := by
  have hAdj := actual_wrapper_adj _ _ _ he
  have hi : ∃ b : B, i.val = .inr b := by
    cases hh : i.val with
    | inl y => rw [hh] at hAdj; exact hAdj.elim
    | inr b => exact ⟨b,rfl⟩
  obtain ⟨b,hb⟩ := hi
  have hB : (keyOf S root hConn (.inr b)).val = i.val := hb ▸ i.property
  refine ⟨⟨b,hB⟩,?_,?_⟩
  · exact (hb ▸ hAdj : S.incidence.Adj (.inl x.val) (.inr b))
  · intro c hc
    rcases full_root_edge_direction S.incidence (.inl root) hConn hFree (S.pointPiece hc) with h|h
    · apply Subtype.ext
      have hC := (cut_high_child_first S root hConn c.val x.val
        (external_is_high S root hConn i he) h).symm.trans c.property
      exact Sum.inr.inj (hC.trans hb)
    · have hX := (cut_keeps_block_to_child S root hConn c.val x.val h).trans c.property
      have hlt := external_earlier S root hConn i he
      change (cut S root hConn).rank (first (cut S root hConn) (.inl x.val)) <
        (cut S root hConn).rank i.val at hlt
      rw [hX] at hlt
      exact (lt_irrefl _ hlt).elim

def sourcePresentation (N : Numbering S root hConn) (hFree : CycleFree S.incidence)
    (hN : ∀ b, OrdinaryBlocks.Nonseparable (S.piece b)) (i : Key S root hConn) :
    Presentation.{u} (packet N i) where
  X := points S root hConn i
  B := Tags S root hConn i
  S := localSystem S root hConn i
  point := N.pt i
  tag := N.tg i
  port := FrameSource.port i
  root := (FrameSource.port i).getD (source_points_nonempty hFree i).some
  exits := namedExit N i
  name_eq := rfl
  conn := localInc_preconnected S root hConn i
  free := local_acyclic S root hConn hFree i
  nonsep := local_nonseparable S root hConn hFree hN i
  root_port := by cases hp : FrameSource.port i <;> simp
  port_block := fun x hx => source_external_port_block hFree i x ((port_eq_iff).mp hx)
  exits_at := by
    intro n x y hx hy
    obtain ⟨u,hu,hx'⟩ := hx
    obtain ⟨v,hv,hy'⟩ := hy
    have he := (exitNumber N i).injective (hu.symm.trans hv)
    exact Subtype.ext (hx'.trans ((congrArg (fun p : Exits i => p.val) he).trans hy'.symm))
  exits_unique := by
    intro x n m hx hy
    obtain ⟨u,hu,hx'⟩ := hx
    obtain ⟨v,hv,hy'⟩ := hy
    have he : u = v := Subtype.ext (hx'.symm.trans hy')
    exact hu.trans ((congrArg (exitNumber N i) he).trans hv.symm)
  exits_owned := by
    intro n x hx hh
    obtain ⟨y,_,hy⟩ := hx
    have hP : External S root hConn i x.val := (port_eq_iff).mp hh.symm
    have hn := external_earlier S root hConn i hP
    rw [hy,y.property.1] at hn
    exact lt_irrefl _ hn

#print axioms sourcePresentation

end
end IU.Root.BlockIncidence.PacketJoin
