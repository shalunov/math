import SharpActualEMTicketHistoryOrders

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 18000000
open IU16410 IU16410.ZFCModel

namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {Y Y' U U' R R' J I S : V.obj}

/-- Pack a strict order together with its entire carrier, including
members that have no strict incident edge. -/
def sharpEMOrderState (V : ZFCModel.{0}) (Y U R : V.obj) : Prop :=
  V.Rel U U Y (fun x y => x = y ∨ V.atPair R x y) ∧
  V.Rel U U R (fun x y => x ≠ y ∧ V.atPair Y x y)

/-- Read the diagonal and the distinct edges on its carrier even
when Y contains extra elements. -/
def sharpEMOrderRead (V : ZFCModel.{0}) (Y U R : V.obj) : Prop :=
  (∀ x, V.mem x U ↔ V.atPair Y x x) ∧
  V.Rel U U R (fun x y => x ≠ y ∧ V.atPair Y x y)

theorem sharp_actual_em_order_state_def (V : ZFCModel.{0}) (y u r : Nat) :
    V.D (fun s => sharpEMOrderState V (s y) (s u) (s r)) := by
  unfold sharpEMOrderState ZFCModel.Rel Ne
  int16410

theorem sharp_actual_em_order_read_def (V : ZFCModel.{0}) (y u r : Nat) :
    V.D (fun s => sharpEMOrderRead V (s y) (s u) (s r)) := by
  unfold sharpEMOrderRead ZFCModel.Rel Ne
  int16410

private theorem emDiagonalBound (h : V.atPair Y U U) :
    V.mem U (V.sUnion (V.sUnion Y)) :=
  (V.laws.union_spec _ _).mpr ⟨V.singleton U,
    (V.laws.union_spec _ _).mpr ⟨_,h,(V.laws.pair_spec _ _ _).mpr (.inl rfl)⟩,
    (V.laws.pair_spec _ _ _).mpr (.inl rfl)⟩

theorem sharp_actual_em_order_read_total (V : ZFCModel.{0}) (Y : V.obj) :
    ∃ U R, sharpEMOrderRead V Y U R := by
  obtain ⟨U,u⟩ := V.cut (V.sUnion (V.sUnion Y)) (V.env Y)
    (fun s => V.atPair (s 1) (s 0) (s 0)) (by int16410)
  obtain ⟨R,r⟩ := V.relate U U (V.env Y)
    (fun s => ¬ s 0 = s 1 ∧ V.atPair (s 2) (s 0) (s 1)) (by int16410)
  exact ⟨U,R,fun x => (u x).trans ⟨And.right,fun h => ⟨emDiagonalBound h,h⟩⟩,r⟩

theorem sharp_actual_em_order_state_read (h : sharpEMOrderState V Y U R) :
    sharpEMOrderRead V Y U R :=
  ⟨fun _ => ⟨fun xu => (h.1.2 _ _ xu xu).mpr (.inl rfl),
    fun d => (sharp_rel_bound h.1 _ _ d).1⟩,h.2⟩

private theorem emOrderRelationUnique {P : V.obj → V.obj → Prop}
    (left : V.Rel U U R P) (right : V.Rel U U R' P) : R = R' := by
  apply V.laws.ext
  intro z
  constructor
  · intro h
    obtain ⟨a,b,au,bu,rfl⟩ := left.1 _ h
    exact (right.2 _ _ au bu).mpr ((left.2 _ _ au bu).mp h)
  · intro h
    obtain ⟨a,b,au,bu,rfl⟩ := right.1 _ h
    exact (left.2 _ _ au bu).mpr ((right.2 _ _ au bu).mp h)

theorem sharp_actual_em_order_read_unique
    (h : sharpEMOrderRead V Y U R) (h' : sharpEMOrderRead V Y U' R') :
    U = U' ∧ R = R' := by
  have eq := V.laws.ext U U' fun x => (h.1 x).trans (h'.1 x).symm
  subst U'
  exact ⟨rfl,emOrderRelationUnique h.2 h'.2⟩

theorem sharp_actual_em_order_state_unique
    (h : sharpEMOrderState V Y U R) (h' : sharpEMOrderState V Y U' R') :
    U = U' ∧ R = R' :=
  sharp_actual_em_order_read_unique (sharp_actual_em_order_state_read h)
    (sharp_actual_em_order_state_read h')

theorem sharp_actual_em_order_pack_unique
    (h : sharpEMOrderState V Y U R) (h' : sharpEMOrderState V Y' U R) : Y = Y' :=
  emOrderRelationUnique h.1 h'.1

theorem sharp_actual_em_order_pack
    (rel : V.Rel U U R (V.atPair R)) (irr : ∀ x, V.mem x U → ¬ V.atPair R x x) :
    ∃ Y, sharpEMOrderState V Y U R := by
  obtain ⟨Y,r⟩ := V.relate U U (V.env R)
    (fun s => s 0 = s 1 ∨ V.atPair (s 2) (s 0) (s 1)) (by int16410)
  change V.Rel U U Y (fun x y => x = y ∨ V.atPair R x y) at r
  refine ⟨Y,r,rel.1,fun x y xu yu => ?_⟩
  dsimp only
  rw [r.2 _ _ xu yu]
  exact ⟨fun h => ⟨fun e => by subst y; exact irr _ xu h,.inr h⟩,
    fun ⟨ne,h⟩ => h.elim (fun e => (ne e).elim) id⟩

theorem sharp_actual_em_order_read_irrefl (h : sharpEMOrderRead V Y U R) :
    V.Rel U U R (V.atPair R) ∧ ∀ x, V.mem x U → ¬ V.atPair R x x :=
  ⟨⟨h.2.1,fun _ _ _ _ => Iff.rfl⟩,fun _ xu edge => ((h.2.2 _ _ xu xu).mp edge).1 rfl⟩

private theorem emOrderReadBounds (h : sharpEMOrderRead V Y U R) (ys : V.mem Y S) :
    V.mem U (V.power (V.sUnion (V.sUnion (V.sUnion S)))) ∧
    V.mem R (V.power (V.sUnion S)) := by
  constructor
  · apply (V.laws.power_spec _ _).mpr
    intro x xu
    have d : V.atPair (V.sUnion S) x x :=
      (V.laws.union_spec _ _).mpr ⟨Y,ys,(h.1 x).mp xu⟩
    exact emDiagonalBound d
  · apply (V.laws.power_spec _ _).mpr
    intro z zr
    obtain ⟨x,y,xu,yu,rfl⟩ := h.2.1 _ zr
    exact (V.laws.union_spec _ _).mpr ⟨Y,ys,((h.2.2 _ _ xu yu).mp zr).2⟩

/-- Two simultaneous internal projections on the original domain,
including when some values are malformed. -/
theorem sharp_actual_em_order_read_extract (jm : V.Map J I S) :
    ∃ F H B C, V.Map F I B ∧ V.Map H I C ∧
      ∀ i, V.mem i I → sharpEMOrderRead V (V.app J i) (V.app F i) (V.app H i) := by
  let B := V.power (V.sUnion (V.sUnion (V.sUnion S)))
  let C := V.power (V.sUnion S)
  obtain ⟨F,f⟩ := V.relate I B (V.env J)
    (fun s => ∃ Y R, V.atPair (s 2) (s 0) Y ∧ sharpEMOrderRead V Y (s 1) R)
    (by repeat first | apply sharp_actual_em_order_read_def | apply D.atPair | apply D.both | apply D.some)
  obtain ⟨H,h⟩ := V.relate I C (V.env J)
    (fun s => ∃ Y U, V.atPair (s 2) (s 0) Y ∧ sharpEMOrderRead V Y U (s 1))
    (by repeat first | apply sharp_actual_em_order_read_def | apply D.atPair | apply D.both | apply D.some)
  change V.Rel I B F (fun i U => ∃ Y R, V.atPair J i Y ∧ sharpEMOrderRead V Y U R) at f
  change V.Rel I C H (fun i R => ∃ Y U, V.atPair J i Y ∧ sharpEMOrderRead V Y U R) at h
  obtain ⟨fm,fr⟩ := f.map (fun i hi => by
    obtain ⟨U,R,r⟩ := sharp_actual_em_order_read_total V (V.app J i)
    obtain ⟨ys,iy⟩ := jm.2 i hi
    refine ⟨U,(emOrderReadBounds r ys).1,⟨_,R,iy,r⟩,?_⟩
    rintro U' _ ⟨Y,R',e,r'⟩
    rw [← map_at jm e] at r'
    exact (sharp_actual_em_order_read_unique r' r).1)
  obtain ⟨hm,hr⟩ := h.map (fun i hi => by
    obtain ⟨U,R,r⟩ := sharp_actual_em_order_read_total V (V.app J i)
    obtain ⟨ys,iy⟩ := jm.2 i hi
    refine ⟨R,(emOrderReadBounds r ys).2,⟨_,U,iy,r⟩,?_⟩
    rintro R' _ ⟨Y,U',e,r'⟩
    rw [← map_at jm e] at r'
    exact (sharp_actual_em_order_read_unique r' r).2)
  refine ⟨F,H,B,C,fm,hm,fun i hi => ?_⟩
  obtain ⟨Y,R,e,r⟩ := fr i hi
  obtain ⟨Y',U',e',r'⟩ := hr i hi
  rw [← map_at jm e] at r
  rw [← map_at jm e'] at r'
  exact (sharp_actual_em_order_read_unique r r').2 ▸ r

theorem sharp_actual_em_order_state_extract (jm : V.Map J I S)
    (valid : ∀ i, V.mem i I → ∃ U R, sharpEMOrderState V (V.app J i) U R) :
    ∃ F H B C, V.Map F I B ∧ V.Map H I C ∧
      ∀ i, V.mem i I → sharpEMOrderState V (V.app J i) (V.app F i) (V.app H i) := by
  obtain ⟨F,H,B,C,fm,hm,read⟩ := sharp_actual_em_order_read_extract jm
  refine ⟨F,H,B,C,fm,hm,fun i hi => ?_⟩
  obtain ⟨U,R,h⟩ := valid i hi
  obtain ⟨e,d⟩ := sharp_actual_em_order_read_unique (read i hi) (sharp_actual_em_order_state_read h)
  rw [e,d]
  exact h

end IU13B2.Dyadic.InternalTree.Loom
