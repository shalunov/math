import B2MoveSquare
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 13000000
open IU16410 IU16410.ZFCModel IU11121.Forcing IU11121.Extension IU13B2.Dyadic.Cross
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {O : IU11121.Forcing.Order V.toSets} {S : Set V.obj}
variable {B x y a b c u v k X Y T f α β γ τ ρ ξ : V.obj}
variable {M : Presentation O} {g : Generic O S}
variable {s t : Nat → V.obj}

variable {R : V.obj → V.obj → Prop} {n : Nat}

theorem fixedAt.address (a : fixedAt V B R n α) (b : fixedAt V B R n β)
    (h : Tape V α X Y β f) : fixedAt V B R (n+4) f := by
  obtain ⟨G,u,r⟩ := sharp_address_inverse_exists V h
  let w := push G (push X (V.env β))
  have wc (i : Nat) : fixedAt V B R (n+3) (w i) := by
    rcases i with _|_|i
    · exact a.inverse b h u
    · exact (a.square h.square).grow (by omega)
    exact b.grow (by omega)
  refine fixedAt.collect (d := sharpBConverse.compile) (sharp_marked_same_tape_address_in h) wc ?_
  intro z zc
  rw [sharp_sat_bounded _ _ (sharp_marked_push_in (fun i => (wc i).1) zc),sharp_bconverse_sat]
  constructor
  · intro t
    obtain ⟨x,m,rfl⟩ := h.map.1 _ t
    have q := (h.map.2 _ m).1
    exact ⟨_,_,m,q,rfl,(r _ _ q m).mpr t⟩
  rintro ⟨x,y,m,q,rfl,l⟩
  exact (r _ _ q m).mp l

theorem fixedAt.rosterEdges (a : fixedAt V B R n α) (b : fixedAt V B R n β)
    (c : fixedAt V B R n B) (h : Marked V α X Y β f B T k x) :
    ∃ E, fixedAt V B R (n+5) E ∧ sharpRosterEdges V α E k := by
  obtain ⟨E,ec,r⟩ := sharp_marked_same_tape_decoded_edges h
  let w := push α (push β (push f (V.env B)))
  have wc (i : Nat) : fixedAt V B R (n+4) (w i) := by
    rcases i with _|_|_|i
    · exact a.grow (by omega)
    · exact b.grow (by omega)
    · exact a.address b h.addresses
    exact c.grow (by omega)
  refine ⟨E,fixedAt.collect (d := sharpBTapeEdge.compile) ec wc ?_,?_,?_⟩
  · intro z zc
    rw [sharp_sat_bounded _ _ (sharp_marked_push_in (fun i => (wc i).1) zc),sharp_btape_edge_sat,r]
    constructor
    · rintro ⟨i,j,ii,ji,rfl,m⟩
      have q := h.addresses.map.2 _ ((h.addresses.square.2.1 _).mpr ⟨_,_,ii,ji,rfl⟩)
      have ne : i ≠ j := by rintro rfl; exact not_self m
      exact ⟨_,_,ii,ji,rfl,ne,_,q.1,q.2,(h.bit _ _ ii ji).mpr (.inl m)⟩
    rintro ⟨i,j,ii,ji,rfl,l,_,_,d,g⟩
    exact ⟨_,_,ii,ji,rfl,((h.bit _ _ ii ji).mp
      ((map_at h.addresses.map d).symm ▸ g)).resolve_right (fun p => l p.1)⟩
  · intro i j t
    obtain ⟨_,_,m,q,e,_⟩ := (r _).mp t
    obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) e
    exact ⟨m,q⟩
  intro i j m q
  constructor
  · intro t
    obtain ⟨_,_,_,_,e,d⟩ := (r _).mp t
    obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) e
    exact d
  exact fun t => (r _).mpr ⟨_,_,m,q,rfl,t⟩

end IU13B2.Dyadic.InternalTree.Loom
