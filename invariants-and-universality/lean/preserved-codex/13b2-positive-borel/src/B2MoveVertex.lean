import B2MoveAddresses
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 13000000
open IU16410 IU16410.ZFCModel IU11121.Forcing IU11121.Extension IU13B2.Dyadic.Cross
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {O : IU11121.Forcing.Order V.toSets} {S : Set V.obj}
variable {B x y a b c u v k X Y T f α β γ τ ρ ξ : V.obj}
variable {M : Presentation O} {g : Generic O S}
variable {s t : Nat → V.obj}

theorem whole_roster {E : V.obj} (h : Marked V α X Y β f B T k x)
    (d : sharpRosterEdges V α E k) : sharpCollapseEquation V α E k T := by
  refine ⟨h.map,?_⟩
  intro i y p z
  obtain ⟨m,r⟩ := pair_domain h.map p
  constructor
  · intro a
    obtain ⟨j,n,e⟩ := h.total _ (h.trans _ r _ a)
    exact ⟨j,(d.2 _ _ n m).mpr (by rw [e,map_at h.map p]; exact a),e ▸ (h.map.2 _ n).2⟩
  rintro ⟨j,b,u⟩
  have e := (d.2 _ _ (pair_domain h.map u).1 m).mp b
  rwa [map_at h.map u,map_at h.map p] at e

def rosterValue : Formula := sharpFEx (sharpFEx (sharpFAnd
  (sharpBCollapseEquation 3 4 0 1).compile (sharpBAtPair 0 5 2).compile))

theorem rosterValue.read {E i : V.obj} (h : Marked V α X Y β f B T k x)
    (d : sharpRosterEdges V α E k) (e : sharpLiteralConstructible V B E) (m : V.mem i α) :
    markedDefines V B (push α (push E (V.env i))) rosterValue (V.app k i) := by
  obtain ⟨_,kc,tc⟩ := sharp_marked_actual_packet_in h
  have ac := sharp_literal_constructible_all_ordinals V B h.addresses.square.1
  have ic := sharp_literal_constructible_transitive V B _ _ ac m
  have yc := sharp_literal_constructible_transitive V B _ _ tc (h.map.2 _ m).1
  refine ⟨yc,?_⟩
  intro y p
  let w := push y (push α (push E (V.env i)))
  have wc : ∀ j, sharpLiteralConstructible V B (w j) :=
    sharp_marked_push_in (sharp_marked_push_in (sharp_marked_push_in (fun _ => ic) e) ac) p
  have spec (F U) (l : sharpLiteralConstructible V B U) (q : sharpLiteralConstructible V B F) :
      sharpSat V B (push F (push U w)) (sharpFAnd (sharpBCollapseEquation 3 4 0 1).compile
        (sharpBAtPair 0 5 2).compile) ↔ sharpCollapseEquation V α E F U ∧ V.atPair F i y := by
    have c := sharp_marked_push_in (sharp_marked_push_in wc l) q
    exact (sharp_sat_and _ _ _).trans (and_congr
      ((sharp_sat_bounded _ _ c).trans (sharp_bcollapse_equation_sat _ _ _ _ _))
      (sharp_sat_label_entry _ _ _ _ c))
  unfold rosterValue
  simp only [sharp_sat_exist]
  constructor
  · rintro ⟨U,l,F,q,z⟩
    obtain ⟨eq,t⟩ := (spec _ _ l q).mp z
    have a := sharp_collapse_roster_unique h.map h.total h.trans d
      ⟨fun _ b => b,fun _ _ _ b _ => b⟩ eq
    exact (map_at h.map ((a _ _ m).mpr t)).symm
  intro a
  exact ⟨T,tc,k,kc,(spec _ _ tc kc).mpr ⟨whole_roster h d,a.symm ▸ (h.map.2 _ m).2⟩⟩

theorem tape_parameter_fixed {R : V.obj → V.obj → Prop}
    (h : Marked V α X Y β f B T k x) (a : R α α) (b : R β β) (c : R B B)
    (ok : ∀ i, V.mem i α → R i i) (p : V.mem y T) : fixedAt V B R 6 y := by
  have ac := sharp_literal_constructible_all_ordinals V B h.addresses.square.1
  have bc := sharp_literal_constructible_all_ordinals V B h.addresses.ord
  have cc := sharp_marked_own_parameter h.addresses.ord h.bounded
  obtain ⟨E,l,d⟩ := (fixedAt.input (n := 0) ac a).rosterEdges
    (fixedAt.input bc b) (fixedAt.input cc c) h
  obtain ⟨i,m,rfl⟩ := h.total _ p
  refine fixedAt.add (rosterValue.read h d l.1 m) ?_
  intro j
  rcases j with _|_|j
  · exact fixedAt.input ac a
  · exact l
  exact fixedAt.input (sharp_literal_constructible_transitive V B _ _ ac m) (ok _ m)

end IU13B2.Dyadic.InternalTree.Loom
