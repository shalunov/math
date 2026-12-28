import SharpDecodedRootScope
set_option autoImplicit false
set_option warningAsError true
open IU16410 IU16410.ZFCModel
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}}

theorem sharp_tag_lt (V : ZFCModel.{0}) (a b : Nat) (h : a < b) :
    V.mem (sharpTag V a) (sharpTag V b) := by
  induction b with
  | zero => exact False.elim (Nat.not_lt_zero _ h)
  | succ b ih =>
    change V.mem (sharpTag V a) (V.succ (sharpTag V b))
    obtain e|e := Nat.lt_succ_iff_lt_or_eq.mp h
    · exact (V.mem_succ _ _).mpr (.inl (ih e))
    · exact (V.mem_succ _ _).mpr (.inr (congrArg (sharpTag V) e))

theorem sharp_empty_mask (V : ZFCModel.{0}) :
    V.mem V.empty (sharpLiteralMasks V) := by
  unfold sharpLiteralMasks
  apply (V.laws.union_spec _ _).mpr
  refine ⟨_,(V.laws.union_spec _ _).mpr ⟨_,(V.laws.pair_spec _ _ _).mpr (.inl rfl),
    (V.laws.pair_spec _ _ _).mpr (.inl rfl)⟩, (V.laws.pair_spec _ _ _).mpr (.inl rfl)⟩

theorem sharp_literal_mask_tags {m t : V.obj} (hm : V.mem m (sharpLiteralMasks V))
    (ht : V.mem t m) :
    t = sharpTag V 0 ∨ t = sharpTag V 1 ∨ t = sharpTag V 2 ∨ t = sharpTag V 3 ∨
      t = sharpTag V 4 ∨ t = sharpTag V 5 ∨ t = sharpTag V 6 ∨ t = sharpTag V 7 := by
  unfold sharpLiteralMasks at hm
  obtain ⟨X,hX,hxm⟩ := (V.laws.union_spec _ _).mp hm
  obtain ⟨Y,hY,hyx⟩ := (V.laws.union_spec _ _).mp hX
  rcases (V.laws.pair_spec _ _ _).mp hY with rfl|rfl
  · rcases (V.laws.pair_spec _ _ _).mp hyx with rfl|rfl
    · rcases (V.laws.pair_spec _ _ _).mp hxm with rfl|rfl
      · exact (V.laws.empty_spec t ht).elim
      · rcases (V.laws.pair_spec _ _ _).mp ht with e|e
        · exact .inl e
        · exact .inr (.inl e)
    · rcases (V.laws.pair_spec _ _ _).mp hxm with rfl|rfl
      · rcases (V.laws.pair_spec _ _ _).mp ht with e|e
        · exact .inr (.inr (.inl e))
        · exact .inr (.inr (.inr (.inl e)))
      · have eq := ((V.laws.pair_spec _ _ _).mp ht).elim id id
        exact .inr (.inr (.inr (.inr (.inl eq))))
  · have eq := ((V.laws.pair_spec _ _ _).mp hyx).elim id id
    subst X
    rcases (V.laws.pair_spec _ _ _).mp hxm with rfl|rfl
    · rcases (V.laws.pair_spec _ _ _).mp ht with e|e
      · exact .inr (.inr (.inr (.inr (.inr (.inl e)))))
      · exact .inr (.inr (.inr (.inr (.inr (.inr (.inl e))))))
    · have eq := ((V.laws.pair_spec _ _ _).mp ht).elim id id
      exact .inr (.inr (.inr (.inr (.inr (.inr (.inr eq))))))

theorem sharp_active_tag_bound {e t i j : V.obj}
    (g : sharpCodeGrammar V V.omega (sharpLiteralMasks V) e)
    (ht : V.mem t V.omega) (hi : V.mem i V.omega) (h : sharpTagAt V e t i j) :
    V.mem t (sharpTag V 8) := by
  obtain ⟨m,hm,read⟩ := g.2 i hi
  rcases sharp_literal_mask_tags hm ((read t ht).mp ⟨j,h⟩) with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals exact sharp_tag_lt V _ _ (by decide)

end IU13B2.Dyadic.InternalTree.Loom
