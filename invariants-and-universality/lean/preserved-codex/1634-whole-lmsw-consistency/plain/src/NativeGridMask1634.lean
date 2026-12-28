import NativePairMask1634

/-! The grid records all occupied inner rows at every point occurring
anywhere in the current inner condition. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2500000
namespace IU1634.Native
open IU16410 (ZFCModel ordered_inj)
open IU16410.CohenRealization IU16410.ZFCModel IU11121.Forcing
open IU16410.Construct (join join_iff join_bound)
noncomputable section
namespace Lock
variable {V : ZFCModel.{0}} {T B k K A d r i p q t : V.obj}
variable {v : Scale V} {D : Orders v}


def Used (V : ZFCModel.{0}) (p y : V.obj) := ∃ i, V.atPair (pts V p) i y

def Grid (V : ZFCModel.{0}) (p q : V.obj) :=
  ∀ i y, V.mem i (dom V p) → V.mem i (dom V q) → Used V p y → Used V q y →
    (V.atPair (pts V p) i y ↔ V.atPair (pts V q) i y)

theorem Grid.symm (g : Grid V p q) : Grid V q p :=
  fun _ _ i j r s => (g _ _ j i s r).symm

def cell (V : ZFCModel.{0}) (p z : V.obj) :=
  V.mem (π₀ V z) (dom V p) ∧ Used V p (π₁ V z) ∧ z = V.ordered (π₀ V z) (π₁ V z)

theorem cellDP (V : ZFCModel.{0}) : Internal2 V (cell V) := by
  intro Z C p z a b
  have x := fieldDF V false b
  have y := fieldDF V true b
  unfold cell Used
  apply DP.both (DP.mem x (domDF V a))
  apply DP.both
  · apply DP.some
    exact DP.atPair (ptsDF V a.up) (DF.here _) y.up
  exact DP.eq b (x.ordered y)

theorem points (h : D.plain.valid p) :
    ∃ S, V.AtMost S V.omega ∧ ∀ x, V.mem x S ↔ Used V p x := by
  have a := row_data ⟨V.omega_card,.inl rfl⟩ V.laws.omegaOne_spec (pieces h).inner
  obtain ⟨S,u,l⟩ := image_sub (fieldDF V true) (pts V p) V.omegaTwo (by
    intro t ht
    obtain ⟨x,y,_,j,rfl⟩ := a.edge _ ht
    change V.mem (π₁ V (V.ordered x y)) V.omegaTwo
    rwa [π₁_pair])
  refine ⟨S,IU16410.ZFCModel.trans l a.size,?_⟩
  intro x
  rw [u]
  constructor
  · rintro ⟨t,ht,rfl⟩
    obtain ⟨i,y,_,_,rfl⟩ := a.edge _ ht
    change Used V p (π₁ V (V.ordered i y))
    rw [π₁_pair]
    exact ⟨i,ht⟩
  · exact fun ⟨i,w⟩ => ⟨_,w,π₁_pair _ _ _⟩

theorem cell_mask (D : Orders v) :
    ∃ m : Mask V V.omega (Safe D), ∀ p q, Safe D p → Safe D q → m.Fits p q → Grid V p q := by
  have ik : V.InfiniteCard V.omega := ⟨V.omega_card,.inl rfl⟩
  obtain ⟨W,w⟩ := V.cartesian v.c V.omegaTwo
  obtain ⟨m,u⟩ := bit_mask ik (Safe D) W _ (cellDP V) (by
    intro p hp
    have a := row_data ik V.laws.omegaOne_spec (pieces hp.1).inner
    obtain ⟨S,s,j⟩ := points hp.1
    obtain ⟨T,t⟩ := V.cartesian (dom V p) S
    exact ⟨T,product_low t ik a.dom s,fun _ h => (t _).mpr
      ⟨_,_,h.1,(j _).mpr h.2.1,h.2.2⟩⟩) (fun p t _ => V.mem t (pts V p))
        (fun i j _ => DP.mem j (ptsDF V i))
  refine ⟨m,?_⟩
  intro p q hp _ fit i y a b s t
  have d := row_data ik V.laws.omegaOne_spec (pieces hp.1).inner
  obtain ⟨r,hr⟩ := s
  have k := (w _).mpr ⟨i,y,d.sub _ a,(d.keys hr).2,rfl⟩
  apply u _ _ fit _ k _ _ _ V.laws.infinity.1.1
  · simp only [cell,π₀_pair,π₁_pair]; exact ⟨a,⟨r,hr⟩,trivial⟩
  · simp only [cell,π₀_pair,π₁_pair]; exact ⟨b,t,trivial⟩

theorem inner_locks (h : D.plain.valid q) (m : Grid V p q) (n : Shared V p q) :
    preserve V V.omegaTwo (join V (dom V p) (dom V q)) (join V (pts V p) (pts V q))
      (dom V p) (pts V p) := by
  have d := row_data ⟨V.omega_card,.inl rfl⟩ V.laws.omegaOne_spec (pieces h).inner
  have u : V.sub (pts V p) (join V (pts V p) (pts V q)) := fun _ w => (join_iff _ _ _ _).mpr (.inl w)
  refine ⟨fun _ w => (join_iff _ _ _ _).mpr (.inl w),u,?_⟩
  intro i j hi hj ne x hx
  refine ⟨?_,fun h => ⟨u _ h.1,u _ h.2⟩⟩
  rintro ⟨a,b⟩
  rcases (join_iff _ _ _ _).mp a with f|f <;> rcases (join_iff _ _ _ _).mp b with g|g
  · exact ⟨f,g⟩
  · exact ⟨f,(m _ _ hj (d.keys g).1 ⟨_,f⟩ ⟨_,g⟩).mpr g⟩
  · exact ⟨(m _ _ hi (d.keys f).1 ⟨_,g⟩ ⟨_,f⟩).mpr f,g⟩
  have e := n _ _ hi hj (d.keys f).1 (d.keys g).1 ne
  have y : V.mem x (chosen V q i j) := (meetRow_iff _ _ _ _ _).mpr ⟨hx,f,g⟩
  rw [← e] at y
  exact ((meetRow_iff _ _ _ _ _).mp y).2

end Lock
end
end IU1634.Native
