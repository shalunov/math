module
public import GraftRootSeparationExact
public import AdmittedDemandExact

@[expose] public section
open scoped Cardinal Classical
open SimpleGraph SimpleGraph.Walk
universe u
namespace IU.Root.BlockIncidence
open PacketGraft CountablePackets
noncomputable section

theorem System.graphReach_of_incidence {V B : Type u} (S : System V B)
    (hN : ∀ b, OrdinaryBlocks.Nonseparable (S.piece b))
    (hM : ∀ b, S.members b = (S.piece b).support) {x y : V}
    (hr : S.incidence.Reachable (.inl x) (.inl y)) : S.graph.Reachable x y := by
  let f : V ⊕ B → V := fun z => match z with
    | .inl x => x
    | .inr b => (hN b).hasEdge.choose
  have hf (b : B) : f (.inr b) ∈ (S.piece b).support :=
    ⟨_,(hN b).hasEdge.choose_spec.choose_spec⟩
  have hadj {x y : V ⊕ B} (h : S.incidence.Adj x y) : S.graph.Reachable (f x) (f y) := by
    rcases x with (x|b) <;> rcases y with (y|c)
    · exact h.elim
    · exact ((hN c).connected (hM c ▸ h) (hf c)).mono (S.piece_le c)
    · exact ((hN b).connected (hf b) (hM b ▸ h)).mono (S.piece_le b)
    · exact h.elim
  have hh {x y : V ⊕ B} (p : S.incidence.Walk x y) : S.graph.Reachable (f x) (f y) := by
    induction p with
    | nil => exact Reachable.refl _
    | cons h _ ih => exact (hadj h).trans ih
  exact hh hr.some

namespace PacketGraft
variable {I : Type u} {X B : I → Type u} (D : Graft I X B)
variable (p : ∀ i, X i) (hConn : ∀ i, (D.localSys i).graph.Preconnected)

def insertGraph (i : I) : (D.localSys i).graph →g D.gluedSystem.graph where
  toFun := D.pointIn i
  map_rel' := fun {_ _} h => by
    obtain ⟨t,ht⟩ := iSup_adj.mp h
    exact iSup_adj.mpr ⟨⟨i,t⟩,(D.glued_local_edges_exact i t _ _).mpr ht⟩

include hConn in
theorem start_reaches (i : I) (x : X i) :
    D.gluedSystem.graph.Reachable (D.pointIn i x) (D.pointIn (startOf D i) (p (startOf D i))) := by
  induction hi : D.index i using Nat.strong_induction_on generalizing i with
  | h n ih =>
    cases hu : D.up i with
    | none =>
      rw [start_of_none D hu]
      exact (hConn i x (p i)).map (insertGraph D i)
    | some a =>
      rcases a with ⟨j,z⟩
      have hs : (D.port i).isSome = true := (D.port_iff i).trans (by rw [hu]; rfl)
      let y := (D.port i).get hs
      have hy : some y = D.port i := Option.some_get hs
      have he : D.pointIn i y = D.pointIn j z.val :=
        (Option.some.inj ((D.point_external hy).symm.trans hu)).trans (D.point_owned z).symm
      rw [start_of_some D hu]
      exact ((hConn i x y).map (insertGraph D i)).trans
        (he.symm ▸ ih _ ((D.proper hu).trans_eq hi) j z.val rfl)

include p hConn in
theorem same_start_reachable {x y : D.Points} (h : startOf D x.1 = startOf D y.1) :
    D.gluedSystem.graph.Reachable x y := by
  rcases x with ⟨i,x⟩
  rcases y with ⟨j,y⟩
  have hx := start_reaches D p hConn i x.val
  have hy := start_reaches D p hConn j y.val
  rw [← D.point_owned x,← D.point_owned y]
  exact hx.trans (h.symm ▸ hy.symm)

end PacketGraft

namespace CountablePackets
variable {V W B I : Type u} {S : System V B} {T : System W I}

/-- Reflected reachability handles the infinite-distance case; the same
whole-piece shortest-path comparison handles every reachable pair. -/
theorem preservesEDist_of_onto_components (e : S.Map T) (hO : OntoMembers e)
    (hConn : ∀ x y, T.graph.Reachable (e.point x) (e.point y) → S.graph.Reachable x y)
    (hAcyc : CycleFree T.incidence) : PreservesEDist S.graph T.graph e.point := by
  intro x y
  by_cases hTR : T.graph.Reachable (e.point x) (e.point y)
  · have hSR := hConn x y hTR
    have hSC : CycleFree S.incidence := fun _ c hc =>
      hAcyc (c.map e.incidenceHom) (hc.map e.incidenceHom_injective)
    obtain ⟨p,hp,hpD⟩ := hSR.exists_path_of_dist
    obtain ⟨q,hq,hqD⟩ := hTR.exists_path_of_dist
    obtain ⟨b,pg,hpg⟩ := Chunks.of_isPath p hp
    obtain ⟨c,qg,hqg⟩ := Chunks.of_isPath q hq
    have hPS : (pg.skeleton.map e.incidenceHom).IsPath :=
      (pg.skeleton_path hSC).map e.incidenceHom_injective
    have hQS : qg.skeleton.IsPath := qg.skeleton_path hAcyc
    have he := hAcyc.unique_walk_path _ _ hPS hQS
    have hh : pg.skeleton.support.map (Sum.map e.point e.tag) = qg.skeleton.support := by
      have hs := congrArg Walk.support he
      rwa [Walk.support_map] at hs
    apply le_antisymm
    · calc
        _ ≤ ((p.map e.graphHom).length : ℕ∞) := (p.map e.graphHom).edist_le
        _ = S.graph.edist x y := by rw [Walk.length_map,hpD,hSR.coe_dist_eq_edist]
    · have h := Chunks.compare_length_onto e hO pg qg hh
      rwa [hqg,hqD,hTR.coe_dist_eq_edist] at h
  · rw [edist_eq_top_of_not_reachable hTR,edist_eq_top_of_not_reachable]
    exact fun h => hTR (h.map e.graphHom)

end CountablePackets
namespace OpenReceiver
open MenuNormalization
variable {P : Palette.{u}} {κ m : Cardinal.{u}} {D : Demand P κ m} {M : Bank P κ m}
variable (A : D.Admission M)

theorem actual_starts_of_addresses (i : D.Index) :
    startOf M.frame (A.addr i) = A.addr (startOf D.graft i) := by
  apply start_natural D.graft M.frame A.addr ?_ ?_ i
  · intro j h
    have hu : D.up j = none := by
      cases hu : D.up j with
      | none => rfl
      | some x =>
        rcases x with ⟨k,x⟩
        change D.graftUp j = none at h
        rw [D.up_graph_of_some hu] at h
        cases h
    change M.up (A.addr j) = none
    unfold Bank.up
    have hn : ¬(A.addr j).past ≠ [] := not_not_intro (A.addr_start j hu)
    rw [dite_eq_right hn]
  · intro j k x h
    have hu : D.up j = some ⟨k,x.val⟩ := by
      cases hu : D.up j with
      | none =>
        change D.graftUp j = some ⟨k,x⟩ at h
        rw [D.up_graph_of_none hu] at h
        cases h
      | some z =>
        rcases z with ⟨l,z⟩
        change D.graftUp j = some ⟨k,x⟩ at h
        rw [D.up_graph_of_some hu] at h
        simpa only [Option.some.injEq] using
          congrArg (fun w : D.graft.Points => (⟨w.1,w.2.val⟩ : D.Point)) (Option.some.inj h)
    exact ⟨A.imageOwned k x,A.target_up hu⟩

theorem componentwise_metric :
    PreservesEDist D.graft.gluedSystem.graph M.frame.gluedSystem.graph A.map.point := by
  apply preservesEDist_of_onto_components A.map A.onto_map ?_ M.receiver_no_cycle
  intro x y h
  have hM := reach_start M.frame h
  change startOf M.frame (A.addr x.1) = startOf M.frame (A.addr y.1) at hM
  rw [actual_starts_of_addresses A,actual_starts_of_addresses A] at hM
  apply same_start_reachable D.graft (fun i => (D.pkt i).parent) ?_ (A.addr_injective hM)
  intro i u v
  exact (D.pkt i).sys.graphReach_of_incidence (D.pkt i).whole (D.pkt i).clears
    ((D.pkt i).connected (.inl u) (.inl v))

#print axioms componentwise_metric
end OpenReceiver
end
end IU.Root.BlockIncidence
