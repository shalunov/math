import IU13BNativeRule5SignedTables

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 14000000

open IU16410 IU16410.ZFCModel IU13B1.Large
namespace IU13B1.RankClock.Rule5
variable {V : ZFCModel.{0}}

/-- A pair of objects in the inaccessible level has a common stage
strictly below that level. -/
private theorem signed_ordered_closed {δ W x y : V.obj}
    (ha : Inaccessible V δ) (w : levels V δ W)
    (xx : V.mem x (V.app W δ)) (yy : V.mem y (V.app W δ)) :
    V.mem (V.ordered x y) (V.app W δ) := by
  obtain ⟨a, ad, xa⟩ := (w.2 _ (at_top _ _) _).mp xx
  obtain ⟨b, bd, yb⟩ := (w.2 _ (at_top _ _) _).mp yy
  obtain ⟨c, cd, ac, bc⟩ := IU13B1.Dom.above_both ha ad bd
  obtain ⟨d, dd, cd'⟩ := larger (show V.InfiniteCard δ from ⟨ha.1, .inr ha.2.1⟩) cd
  have xc := (w.2 _ (below_top cd) _).mpr ⟨a, ac, xa⟩
  have yc := (w.2 _ (below_top cd) _).mpr ⟨b, bc, yb⟩
  have pair (z) (zc : V.mem z (V.app W c)) : V.mem (V.pair x z) (V.app W d) :=
    (w.2 _ (below_top dd) _).mpr ⟨c, cd', fun _ ez =>
      ((V.laws.pair_spec _ _ _).mp ez).elim (fun e => e.symm ▸ xc) (fun e => e.symm ▸ zc)⟩
  exact (w.2 _ (at_top _ _) _).mpr ⟨d, dd, fun _ ez =>
    ((V.laws.pair_spec _ _ _).mp ez).elim (fun e => e.symm ▸ pair _ xc)
      (fun e => e.symm ▸ pair _ yc)⟩

/-- Form the exact two tagged sets before using any rank estimates.
No tag is lost even if the input set is unbounded. -/
private theorem signed_tags (V : ZFCModel.{0}) (A B a b : V.obj) :
    ∃ Q, FrozenTags V A B a b Q := by
  obtain ⟨X, left⟩ := V.cartesian (V.singleton a) A
  obtain ⟨Y, right⟩ := V.cartesian (V.singleton b) B
  refine ⟨V.sUnion (V.pair X Y), fun p => (V.laws.union_spec _ _).trans ?_⟩
  constructor
  · rintro ⟨Z, z, pz⟩
    rcases (V.laws.pair_spec _ _ _).mp z with rfl | rfl
    · obtain ⟨t, x, ta, xa, eq⟩ := (left _).mp pz
      rw [(one_value V _ _).mp ta] at eq
      exact .inl ⟨x, eq, xa⟩
    · obtain ⟨t, y, tb, yb, eq⟩ := (right _).mp pz
      rw [(one_value V _ _).mp tb] at eq
      exact .inr ⟨y, eq, yb⟩
  · rintro (⟨x, eq, xa⟩ | ⟨y, eq, yb⟩)
    · exact ⟨X, (V.laws.pair_spec _ _ _).mpr (.inl rfl),
        (left _).mpr ⟨a, x, (one_value V _ _).mpr rfl, xa, eq⟩⟩
    · exact ⟨Y, (V.laws.pair_spec _ _ _).mpr (.inr rfl),
        (right _).mpr ⟨b, y, (one_value V _ _).mpr rfl, yb, eq⟩⟩

theorem frozen_left_tag {A B a b Q x : V.obj}
    (tags : FrozenTags V A B a b Q) (ab : a ≠ b) :
    V.mem (V.ordered a x) Q ↔ V.mem x A := by
  refine (tags _).trans ⟨?_,fun h => .inl ⟨x,rfl,h⟩⟩
  rintro (⟨y,eq,hy⟩ | ⟨y,eq,_⟩)
  · exact (ordered_inj eq).2.symm ▸ hy
  · exact (ab (ordered_inj eq).1).elim

theorem frozen_right_tag {A B a b Q x : V.obj}
    (tags : FrozenTags V A B a b Q) (ab : a ≠ b) :
    V.mem (V.ordered b x) Q ↔ V.mem x B := by
  refine (tags _).trans ⟨?_,fun h => .inr ⟨x,rfl,h⟩⟩
  rintro (⟨y,eq,_⟩ | ⟨y,eq,hy⟩)
  · exact (ab (ordered_inj eq).1.symm).elim
  · exact (ordered_inj eq).2.symm ▸ hy

/-- Compute the actual rank languages, truth bank and signed predicate
from S and g. The bound on these very tables needs only rowwise
containment of the language, allowing a larger ambient packet stock. -/
theorem native_registered_signed_bank
    {δ W : V.obj} (S g Pack : V.obj)
    (ha : Inaccessible V δ) (w : levels V δ W) :
    ∃ L B H A Q,
      V.Map L δ (V.power Pack) ∧ V.Map B δ (V.power Pack) ∧
      (∀ i, V.mem i δ → ∀ p, V.mem p (V.app L i) ↔
        V.mem p Pack ∧ ordinaryFrozenLanguagePair V (V.app W i) i p) ∧
      (∀ i, V.mem i δ → typeTruth V (V.app L i) S g (V.app B i)) ∧
      (∀ p i, V.mem (V.ordered p i) H ↔
        V.mem i δ ∧ V.mem p (V.app L i) ∧ V.mem (V.ordered p g) S) ∧
      (∀ p, V.mem p A ↔ V.mem p Pack ∧ V.mem p (V.app W δ)) ∧
      FrozenTags V A H V.empty V.one Q ∧
      ((∀ i, V.mem i δ → V.sub (V.app L i) (V.app W δ)) →
        V.sub H (V.app W δ) ∧ V.sub A (V.app W δ) ∧ V.sub Q (V.app W δ)) := by
  obtain ⟨T, wm⟩ := w.1
  obtain ⟨Reg, rel⟩ := V.relate δ T (V.env W)
    (fun s => V.atPair (s 2) (s 0) (s 1)) (by sets16410)
  change V.Rel δ T Reg (V.atPair W) at rel
  obtain ⟨rm, reg⟩ := rel.map (by
    intro i id
    have a := wm.2 i (below_top id)
    exact ⟨_, a.1, a.2, fun _ _ e => (map_at wm e).symm⟩)
  obtain ⟨L, lm, lang⟩ := native_ordinary_rank_languages (Pack := Pack) rm
  obtain ⟨P, pr⟩ := V.cartesian Pack δ
  obtain ⟨B, H, bm, hp, truth, bank⟩ := actual_rank_type_bank (S := S) (a := g) lm pr
  have old (i) (id : V.mem i δ) (p) : V.mem p (V.app L i) ↔
      V.mem p Pack ∧ ordinaryFrozenLanguagePair V (V.app W i) i p := by
    rw [map_at wm (reg i id)]
    exact lang i id p
  obtain ⟨A, cut⟩ := V.cut Pack (V.env (V.app W δ))
    (fun s => V.mem (s 0) (s 1)) (by sets16410)
  change ∀ p, V.mem p A ↔ V.mem p Pack ∧ V.mem p (V.app W δ) at cut
  obtain ⟨Q, tags⟩ := signed_tags V A H V.empty V.one
  refine ⟨L, B, H, A, Q, lm, bm, old, truth, bank, cut, tags, ?_⟩
  intro bound
  have od := ha.1.1
  have low : V.sub H (V.app W δ) := by
    intro z hz
    obtain ⟨p, i, _, id, rfl⟩ := (pr _).mp (hp _ hz)
    have pp := ((bank _ _).mp hz).2.1
    exact signed_ordered_closed ha w (bound _ id _ pp) (w.ordinals od (at_top _ _) _ id)
  have lowA : V.sub A (V.app W δ) := fun p hp => ((cut p).mp hp).2
  have small (x) (xw : V.mem x V.omega) := w.ordinals od (at_top _ _) _ (od.1 _ ha.2.1 _ xw)
  have zero := V.laws.infinity.1.1
  have one : V.mem V.one V.omega := V.laws.infinity.1.2 _ zero
  refine ⟨low, lowA, ?_⟩
  intro z hz
  rcases (tags _).mp hz with ⟨p, rfl, pa⟩ | ⟨p, rfl, ph⟩
  · exact signed_ordered_closed ha w (small _ zero) (lowA _ pa)
  · exact signed_ordered_closed ha w (small _ one) (low _ ph)

end IU13B1.RankClock.Rule5
