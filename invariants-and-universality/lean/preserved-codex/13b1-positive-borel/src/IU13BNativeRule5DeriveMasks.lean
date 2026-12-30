import IU13BNativeRule5DeriveStock

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 8000000

open IU16410 IU16410.ZFCModel IU13B1.Large
namespace IU13B1.RankClock.Rule5
variable {V : ZFCModel.{0}}


/- The numerical tag, children and literal masks are the sets from
SharpLiteralDef, with the local Emb.num implementation of numerals. -/
abbrev derivedTag (V : ZFCModel.{0}) := Emb.num V

def derivedChildTags (V : ZFCModel.{0}) :=
  V.sUnion (V.pair (V.pair (derivedTag V 5) (derivedTag V 6)) (V.singleton (derivedTag V 7)))

def derivedLiteralMasks (V : ZFCModel.{0}) :=
  V.sUnion (V.sUnion (V.pair
    (V.pair (V.pair V.empty (V.pair (derivedTag V 0) (derivedTag V 1)))
      (V.pair (V.pair (derivedTag V 2) (derivedTag V 3)) (V.singleton (derivedTag V 4))))
    (V.singleton (V.pair (V.pair (derivedTag V 5) (derivedTag V 6)) (V.singleton (derivedTag V 7))))))

theorem derived_masks_read (V : ZFCModel.{0}) (m : V.obj) :
    V.mem m (derivedLiteralMasks V) ↔
      m = V.empty ∨ m = V.pair (derivedTag V 0) (derivedTag V 1) ∨
      m = V.pair (derivedTag V 2) (derivedTag V 3) ∨ m = V.singleton (derivedTag V 4) ∨
      m = V.pair (derivedTag V 5) (derivedTag V 6) ∨ m = V.singleton (derivedTag V 7) := by
  unfold derivedLiteralMasks
  have union (a b z) : V.mem z (V.sUnion (V.pair a b)) ↔ V.mem z a ∨ V.mem z b := by
    rw [V.laws.union_spec]
    constructor
    · rintro ⟨y,p,q⟩
      rcases (V.laws.pair_spec _ _ _).mp p with rfl|rfl
      · exact .inl q
      · exact .inr q
    · exact fun p => p.elim (fun x => ⟨a,(V.laws.pair_spec _ _ _).mpr (.inl rfl),x⟩)
        (fun y => ⟨b,(V.laws.pair_spec _ _ _).mpr (.inr rfl),y⟩)
  rw [V.laws.union_spec]
  simp only [union,Sets.singleton,V.laws.pair_spec,or_self,or_assoc]
  constructor
  · rintro ⟨_,e,h⟩
    rcases e with rfl|rfl|rfl
    · exact ((V.laws.pair_spec _ _ _).mp h).imp_right (fun a => .inl a)
    · exact .inr (.inr ((V.laws.pair_spec _ _ _).mp h |>.imp_right (fun a => .inl a)))
    · exact .inr (.inr (.inr (.inr ((V.laws.pair_spec _ _ _).mp h))))
  · intro h
    rcases h with h|h|h|h|h|h
    · exact ⟨_,.inl rfl,(V.laws.pair_spec _ _ _).mpr (.inl h)⟩
    · exact ⟨_,.inl rfl,(V.laws.pair_spec _ _ _).mpr (.inr h)⟩
    · exact ⟨_,.inr (.inl rfl),(V.laws.pair_spec _ _ _).mpr (.inl h)⟩
    · exact ⟨_,.inr (.inl rfl),(V.laws.pair_spec _ _ _).mpr (.inr h)⟩
    · exact ⟨_,.inr (.inr rfl),(V.laws.pair_spec _ _ _).mpr (.inl h)⟩
    · exact ⟨_,.inr (.inr rfl),(V.laws.pair_spec _ _ _).mpr (.inr h)⟩

theorem derived_masks_rank {δ H : V.obj} (d : Inaccessible V δ) (h : levels V δ H) :
    ∃ P, V.Product V.omega V.omega P ∧ V.mem (V.power P) (V.app H δ) ∧
      V.mem (derivedChildTags V) (V.app H δ) ∧ V.mem (derivedLiteralMasks V) (V.app H δ) := by
  have w := rank_omega_mem d h
  have t (n) : V.mem (derivedTag V n) (V.app H δ) :=
    h.trans d.1.1 (at_top _ _) _ w _ (Emb.num_mem V n)
  have pair {a b} := @rank_pair_mem V δ H a b d h
  have u := pair (pair (t 5) (t 6)) (pair (t 7) (t 7))
  have l := pair (pair (t 0) (pair (t 0) (t 1))) (pair (pair (t 2) (t 3)) (pair (t 4) (t 4)))
  obtain ⟨P,p⟩ := V.cartesian V.omega V.omega
  exact ⟨P,p,rank_power_mem d h (limit_rank_product_object d h w w p),
    rank_union_mem d h u,rank_union_mem d h (rank_union_mem d h (pair l (pair u u)))⟩

end IU13B1.RankClock.Rule5
