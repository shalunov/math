import B2MoveRankGraph
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 13000000
open IU16410 IU16410.ZFCModel IU11121.Forcing IU11121.Extension IU13B2.Dyadic.Cross
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {O : IU11121.Forcing.Order V.toSets} {S : Set V.obj}
variable {B x y a b c u v k X Y T f α β γ τ ρ ξ : V.obj}
variable {M : Presentation O} {g : Generic O S}
variable {s t : Nat → V.obj}

theorem image_height (o : V.Ordinal α) (lim : ¬∃ j, V.mem j α ∧ α = V.succ j)
    (h : relativeLast V (sharpMarkedDefBase V B) α X)
    (e : classElementary V.mem (fun i => V.mem i X) (sharpLiteralConstructible V B))
    (pc : V.mem M.carrier X) (g : Generic O S)
    {z : (extension M g).obj} (oz : (extension M g).Ordinal z) :
    initialImage M g (fun i => V.mem i X) z ↔ (extension M g).mem z (check M g α) := by
  constructor
  · rintro ⟨i,a,rfl⟩
    obtain ⟨r,t,w⟩ := move_rank_graph o lim h
    have b := sharp_original_ordinal_name_bound M g (sharp_marked_stage_transitive o h) a o t w oz
    have m := (t.2 _ a).1
    have oh := sharp_checked_ordinal M g o
    have u := ((extension_spec M g).1 α _).mpr ⟨_,m,rfl⟩
    rcases ord_compare (M := extension M g) oz (sharp_checked_ordinal M g (ord_mem o m)) with c|c
    · have eq := (extension M g).laws.ext _ _ (fun j => ⟨b j,c j⟩)
      exact eq.symm ▸ u
    exact oh.1 _ u _ c
  intro u
  obtain ⟨i,d,rfl⟩ := ((extension_spec M g).1 _ _).mp u
  obtain ⟨F,H,k⟩ := h
  exact checked_in_initial e pc g ((sharp_marked_stage_ordinals o H _ k _ (ord_mem o d)).mpr d)

theorem lift_actual_initial (o : V.Ordinal α) (lim : ¬∃ j, V.mem j α ∧ α = V.succ j)
    (h : relativeLast V (sharpMarkedDefBase V B) α X)
    (e : classElementary V.mem (fun i => V.mem i X) (sharpLiteralConstructible V B))
    (pc : V.mem M.carrier X) (lc : V.mem M.edges X) (g : Generic O S) :
    let E := extension M g
    ∃ Z : E.obj, (∀ x, E.mem x Z ↔ ∃ i, V.mem i X ∧ g.name i = x) ∧ E.isTrans Z ∧
      (∀ z, E.Ordinal z → (E.mem z Z ↔ E.mem z (check M g α))) ∧
      classElementary E.mem (fun x => E.mem x Z) (sharpMarkedGenericImage M g B) := by
  intro E
  obtain ⟨Z,a,t,c⟩ := lift_set_cut e (sharp_marked_stage_transitive o h) pc lc g
  exact ⟨Z,a,t,fun _ oz => (a _).trans (image_height o lim h e pc g oz),c⟩

end IU13B2.Dyadic.InternalTree.Loom
