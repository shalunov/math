module
public import TwoPointBodyExact
public import ActualOpenPacketCodeExact

@[expose] public section
open scoped Cardinal Classical
open SimpleGraph SimpleGraph.Walk
universe u
namespace IU.Root.BlockIncidence.WholeStar.Body
open OpenMenu MenuNormalization MenuTheorem MenuCut PacketCut PacketJoin ConeCoding
noncomputable section
variable {V J : Type u} {S : System V J} {r x y : V} {t : J} {b : Cardinal.{u}}
variable {hc : S.incidence.Preconnected} {hF : CycleFree S.incidence}
variable (forward : (FullOrientation S r hc).R (.inl x) (.inr t))
variable (hd : x ≠ y) (hT : S.members t = {x,y}) (hY : ∀ a, y ∈ S.members a → a = t)

include forward hF hd hT in
theorem leaf_forward : (FullOrientation S r hc).R (.inr t) (.inl y) := by
  have hy : y ∈ S.members t := hT.symm ▸ (Set.mem_insert_of_mem _ (Set.mem_singleton _))
  rcases full_root_edge_direction S.incidence (.inl r) hc hF (S.pointPiece hy).symm with h|h
  · exact h
  · exact (hd (Sum.inl.inj ((FullOrientation S r hc).unique forward h))).elim

include forward hF hd hT hY in
theorem leaf_no_forward {z : V ⊕ J} (h : (FullOrientation S r hc).R (.inl y) z) : False := by
  rcases z with v|a
  · exact (show False from actual_wrapper_adj _ _ _ h).elim
  · have he := hY a (actual_wrapper_adj _ _ _ h)
    subst a
    have h₁ := (FullOrientation S r hc).raises h
    have h₂ := (FullOrientation S r hc).raises (leaf_forward (hF:=hF) forward hd hT)
    omega

include forward hF hd hT hY in
theorem terminal_nodes {z : V ⊕ J} :
    InCone S r hc b t z ↔ z = .inr t ∨ z = .inl y := by
  constructor
  · intro h
    induction h with
    | refl => exact Or.inl rfl
    | @tail a c p he ih =>
      rcases ih with rfl|rfl
      · rcases c with c|a
        · have hm : c ∈ S.members t := actual_wrapper_adj _ _ _ he
          rw [hT] at hm
          rcases Set.mem_insert_iff.mp hm with rfl|hac
          · have h₁ := (FullOrientation S r hc).raises ⟨trivial,he.2⟩
            have h₂ := (FullOrientation S r hc).raises forward
            omega
          · exact Or.inr (congrArg Sum.inl (Set.mem_singleton_iff.mp hac))
        · exact (show False from actual_wrapper_adj _ _ _ he).elim
      · exact (leaf_no_forward (hF:=hF) forward hd hT hY ⟨trivial,he.2⟩).elim
  · rintro (rfl|rfl)
    · exact .refl
    · exact .single ⟨trivial,(leaf_forward (hF:=hF) forward hd hT).2⟩

include forward hF hd hT hY in
theorem terminal_packet_is_two {P : Palette.{u}} {κ m : Cardinal.{u}}
    (L : Laws S P κ m) (hm : m < b) (hb : ℵ₀ ≤ b)
    (hC : Cardinal.mk (S.members t) ≤ b) (hSmall : valency (S.piece t) x < b) :
    TwoPoint (actualPacket S r hc b t x forward hF L hm hb hC hSmall) := by
  let e := pointRename S r hc b t x hF L hm hb hC
  let f := tagRename S r hc b t x hF L hm hb hC
  have hS : OpenPoints S r hc b t x = {x,y} := by
    ext a
    change (InCone S r hc b t (.inl a) ∨ a = x) ↔ a ∈ ({x,y} : Set V)
    rw [terminal_nodes (hF:=hF) forward hd hT hY]
    simp [or_comm]
  have hK : OpenTags S r hc b t = {t} := by
    ext a
    exact (terminal_nodes (hF:=hF) forward hd hT hY).trans (by simp)
  refine ⟨(Cardinal.mk_congr e).symm.trans (hS.symm ▸ ForestMenus.pair_size hd),?_,?_⟩
  · intro a
    obtain ⟨u,rfl⟩ := f.surjective a
    have hU : u.val ∈ ({t} : Set J) := hK ▸ u.property
    have he : u = ⟨t,.refl⟩ := Subtype.ext (Set.mem_singleton_iff.mp hU)
    exact congrArg f he
  · intro a
    obtain ⟨u,rfl⟩ := e.surjective a
    rw [actual_exit]
    cases hE : label S r hc b t x hF L u with
    | none => rfl
    | some d =>
      obtain ⟨hp,ho,_⟩ := label_some S r hc b t x hF L hE
      have hu : u.val = y := by
        have hu : u.val ∈ ({x,y} : Set V) := hS ▸ u.property
        exact Set.mem_singleton_iff.mp ((Set.mem_insert_iff.mp hu).resolve_left hp)
      have hZ : IsEmpty (ChildTag S r hc y) := ⟨fun a => leaf_no_forward (hF:=hF) forward hd hT hY a.property⟩
      have hq : childWeight S r hc y = 0 := by
        unfold childWeight
        exact Cardinal.mk_eq_zero _
      rw [hu,hq] at ho
      exact (Cardinal.aleph0_pos.not_ge (hb.trans ho)).elim

#print axioms terminal_packet_is_two
end
end IU.Root.BlockIncidence.WholeStar.Body
