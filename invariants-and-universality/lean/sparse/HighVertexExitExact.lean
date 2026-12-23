module
public import DummyOrientationExact

@[expose] public section
open scoped Cardinal Classical
open SimpleGraph
universe u
namespace IU.Root.BlockIncidence.WholeStar.CompleteBody
open OpenMenu PacketGraft MenuGraft MenuNormalization IU.ValencyUpper OrdinaryBlocks CountablePackets
open PacketCut PacketJoin MenuCut
noncomputable section
variable {P : Palette.{u}} {κ m b : Cardinal.{u}} (A : Packet P κ m b)
local notation "F₀" => closedSystem A
local notation "U₀" => rootedSystem A

theorem local_nonexit_degree_lt (hm : m < b) (hB : ℵ₀ ≤ b)
    (hC : ∀ t, Cardinal.mk (A.sys.members t) ≤ m) {x : A.points}
    (hx : x ≠ A.parent) (he : A.exit x = none) : A.wanted x < b := by
  have hi : Cardinal.mk (Incoming A.sys A.inTag x) < b := by
    cases hk : A.inTag x with
    | none => rw [incomingNone_zero A.sys A.inTag x hk]; exact Cardinal.aleph0_pos.trans_le hB
    | some t =>
      rw [Cardinal.mk_congr (incomingSomeEquiv A.sys A.inTag x hk)]
      exact (((Cardinal.mk_le_mk_of_subset (fun _ hy => (A.sys.supported hy).2)).trans (hC t))).trans_lt hm
  unfold Packet.wanted
  rw [he]
  change valency A.sys.graph x < b
  rw [actual_degree_split A.sys A.acyclic A.inTag]
  exact Cardinal.add_lt_of_lt hB hi (A.insideBelow x hx he)

theorem high_vertex_from_exit (hM : ℵ₀ ≤ m) (hm : m < b) (hB : ℵ₀ ≤ b)
    (hC : ∀ t, Cardinal.mk (A.sys.members t) ≤ m)
    {v : Option (complete A).Points} (hv : b ≤ valency (U₀).graph v) :
    ∃ x : A.points, ∃ d : DegreeCode κ, v = (rootedImage A).point x ∧ A.exit x = some d := by
  cases v with
  | none =>
    have h := (rootedBridge A).degree
    exact ((Cardinal.one_lt_aleph0.trans_le hB).not_ge (h ▸ hv)).elim
  | some v =>
    obtain ⟨i,z⟩ := v
    cases i with
    | none =>
      let x : A.points := z.val
      have he : (rootedImage A).point x = some ⟨none,z⟩ :=
        (rootedImage_points A x).trans (congrArg some ((complete A).point_owned z))
      rw [← he] at hv
      by_cases hP : x = A.parent
      · have h := old_parent_low A hM hB hC
        rw [hP,rootedImage_points,OrdinaryBlocks.system_graph] at hv
        exact (hm.not_ge (hv.trans h)).elim
      · rw [rootedImage_degree A hB hP] at hv
        cases hE : A.exit x with
        | none => exact ((local_nonexit_degree_lt A hm hB hC hP hE).not_ge hv).elim
        | some d => exact ⟨x,d,he.symm,hE⟩
    | some w =>
      have hN : (⟨some w,z⟩ : (complete A).Points) ≠ augmentRoot A := by
        intro h
        have h' := (complete A).point_owned (rootOf A A.parent)
        have he : (some w : Index A) = none :=
          congrArg Sigma.fst (h.trans h')
        cases he
      rw [OrdinaryBlocks.system_graph,old_valency A _ hN,
        closed_degree_exact (complete A) ⟨some w,z⟩ (leaf_no_children A z)] at hv
      have hl : valency BridgePacket.base.graph z.val ≤ 2 :=
        (Cardinal.mk_subtype_le _).trans_eq BridgePacket.base_size
      exact (((by simp : (2 : Cardinal.{u}) < ℵ₀).trans_le hB).not_ge (hv.trans hl)).elim

#print axioms high_vertex_from_exit
end
end IU.Root.BlockIncidence.WholeStar.CompleteBody
