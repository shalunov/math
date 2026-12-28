import CanvasSettle1634
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2500000
namespace IU1634.Native
open IU16410 (ZFCModel ordered_inj)
open IU16410.CohenRealization IU16410.ZFCModel IU11121.Forcing
open IU16410.Construct (join join_iff join_bound)
noncomputable section
namespace Canvas
open Lock
variable {V : ZFCModel.{0}} {T B k K A d r i p q t : V.obj}

variable {X Y Z H C R S L F O W u j m x y z : V.obj}
namespace System
variable {g : System V}
variable {M : V.obj}

theorem tintDP (g : System V) (p M r F H : V.obj) : Bin V (g.tint p M r F H) := by
  unfold tint suggest near
  apply DP.either
  · slots1634
  apply DP.both
  · slots1634
  apply DP.some
  apply DP.both
  · slots1634
  apply DP.both
  · slots1634
  apply DP.both
  · slots1634
  exact g.hitDP (DF.here _) (((DF.const _ g.W).ev (DF.here _).up.up).ordered
    ((DF.const _ g.W).ev (DF.here _).up)) (DF.const _ p)

structure Added (g : System V) (p M r F H q : V.obj) : Prop where
  valid : Raw V g.T g.R q
  st : stages V q = stages V p
  dom : ∀ x, V.mem x (vertices V q) ↔ V.mem x (vertices V p) ∨ x = r
  ink_eq : ∀ i x, V.atPair (ink V q) i x ↔ near V p M r i x
  edge : ∀ x y, Boundary V p r x y → (V.atPair (bits V q) x y ↔ g.tint p M r F H x y)
  down : Strong V q p

theorem paint (hr : V.mem r V.omegaTwo) (hp : (g.cut r).valid p)
    (s : V.sub M (stages V p)) (e : ∀ i, V.mem i M → V.atPair g.R i r) (F H : V.obj) :
    ∃ q, g.Added p M r F H q := by
  let D := join V (vertices V p) (V.singleton r)
  have d (x) : V.mem x D ↔ V.mem x (vertices V p) ∨ x = r := by
    unfold D; rw [join_iff,V.singleton_iff_mem]
  have old {y} (k : V.mem y (vertices V p)) : y ≠ r :=
    fun eq => never (eq ▸ hp.2.1 _ k)
  have di : V.sub (vertices V p) D := fun _ v => (d _).mpr (.inl v)
  obtain ⟨P,u⟩ := V.defineRel (stages V p) D (near V p M r) (by unfold near;slots1634)
  have a (i x) : V.atPair P i x ↔ near V p M r i x := by
    constructor
    · intro k
      obtain ⟨v,w⟩ := endpoints u.1 k
      exact (u.2 _ _ v w).mp k
    intro k
    have m : V.mem i (stages V p) ∧ V.mem x D := by
      rcases k with j|⟨rfl,l⟩
      · exact ⟨(hp.1.pt j).1,di _ (hp.1.pt j).2⟩
      exact ⟨s _ l,(d _).mpr (.inr rfl)⟩
    exact (u.2 _ _ m.1 m.2).mpr k
  obtain ⟨E,v⟩ := V.defineRel D D (fun x y =>
    ((x = r ∨ y = r) ∧ g.tint p M r F H x y) ∨ (x ≠ r ∧ y ≠ r ∧ V.atPair (bits V p) x y))
    (by
      apply DP.either
      · apply DP.both _ (g.tintDP p M r F H)
        slots1634
      unfold Ne
      slots1634)
  have b : Raw V g.T g.R (tile V (stages V p) D P E) := by
    simp only [Raw,tile,stages,vertices,ink,bits,π₀_pair,π₁_pair]
    refine ⟨trivial,hp.1.2.1,⟨?_,join_bound (omegaInf V) hp.1.2.2.1.2
      (finite_low (V.finite_single _) (omegaInf V))⟩,u.1,?_,v.1⟩
    · intro z hz
      rcases (d _).mp hz with j|rfl
      · exact hp.1.2.2.1.1 _ j
      exact hr
    intro t ht
    obtain ⟨i,x,_,_,rfl⟩ := u.1 _ ht
    rcases (a _ _).mp ht with w|⟨rfl,l⟩
    · exact hp.1.2.2.2.2.1 _ w
    exact e _ l
  refine ⟨_,b,?_,?_,?_,?_,?_⟩
  all_goals simp only [Strong,tile,stages,vertices,ink,bits,π₀_pair,π₁_pair]
  · exact d
  · exact a
  · intro x y h
    rw [v.2 _ _ ((d _).mpr h.1) ((d _).mpr h.2.1)]
    exact ⟨fun j => j.elim And.right fun k => (h.2.2.elim k.1 k.2.1).elim,fun j => .inl ⟨h.2.2,j⟩⟩
  refine ⟨fun _ h => h,di,?_,?_⟩
  · intro i y _ hy
    rw [a]
    exact ⟨fun j => j.elim id fun k => (old hy k.1).elim,Or.inl⟩
  intro x y hx hy
  rw [v.2 _ _ (di _ hx) (di _ hy)]
  exact ⟨fun j => j.elim (fun k => (k.1.elim (old hx) (old hy)).elim) (fun k => k.2.2),
    fun j => .inr ⟨old hx,old hy,j⟩⟩
end System
end Canvas
end
end IU1634.Native
