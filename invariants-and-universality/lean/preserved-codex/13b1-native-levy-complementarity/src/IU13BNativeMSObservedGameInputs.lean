import IU13BNativeMSNumericRejectingTree

namespace IU13B1.NativeProjection
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU13B.ModelBT.Wadge IU13B.ModelBT.Wadge.Projective
open IU13B2.Dyadic.StemCode IU13B2.Dyadic.InternalTree.Loom
open IU13B1.Skipped
variable {M : ZFCModel.{0}}

def ObservedGameInputs (M : ZFCModel.{0}) (π l r z a n : M.obj) :=
  ∀ k b, M.mem k n → M.mem b n →
    (Address M π M.empty k b → (M.mem k l ↔ M.mem b a)) ∧
    (Address M π M.one k b → (M.mem k r ↔ M.mem b a)) ∧
    (Address M π M.two k b → (M.mem k z ↔ M.mem b a))

theorem actual_inputs_iff_all_observed {π l r z a : M.obj}
    (grid : Grid M π) :
    Inputs M π l r z a ↔ ∀ n, M.mem n M.omega → ObservedGameInputs M π l r z a n := by
  have w0 := M.laws.infinity.1.1
  have w1 := M.laws.infinity.1.2 _ w0
  have w2 := M.laws.infinity.1.2 _ w1
  constructor
  · intro h n nw k b kn bn
    have wk := M.omega_ord.1 _ nw _ kn
    exact ⟨fun ad => (h _ wk).1.trans (read_grid grid ad),
      fun ad => (h _ wk).2.1.trans (read_grid grid ad),
      fun ad => (h _ wk).2.2.trans (read_grid grid ad)⟩
  · intro h k kw
    have g i y (iw : M.mem i M.omega)
        (read : ∀ n b, M.mem n M.omega → M.mem k n → M.mem b n →
          Address M π i k b → (M.mem k y ↔ M.mem b a)) :
        M.mem k y ↔ Bit M π a i k := by
      obtain ⟨b,bw,ad⟩ := grid.total iw kw
      rcases M.omega_ord.2.2 _ _ kw bw with eq | lt | gt
      · subst b
        have p : M.mem k (M.succ k) := (M.mem_succ _ _).mpr (.inr rfl)
        exact (read _ _ (M.laws.infinity.1.2 _ kw) p p ad).trans (read_grid grid ad).symm
      · exact (read _ _ (M.laws.infinity.1.2 _ bw) ((M.mem_succ _ _).mpr (.inl lt))
          ((M.mem_succ _ _).mpr (.inr rfl)) ad).trans (read_grid grid ad).symm
      · exact (read _ _ (M.laws.infinity.1.2 _ kw) ((M.mem_succ _ _).mpr (.inr rfl))
          ((M.mem_succ _ _).mpr (.inl gt)) ad).trans (read_grid grid ad).symm
    exact ⟨g _ _ w0 (fun n b nw kn bn => (h _ nw _ _ kn bn).1),
      g _ _ w1 (fun n b nw kn bn => (h _ nw _ _ kn bn).2.1),
      g _ _ w2 (fun n b nw kn bn => (h _ nw _ _ kn bn).2.2)⟩

theorem observed_game_inputs_is_prefix_local
    {π l l' r r' z z' a a' n : M.obj}
    (ls : same M n l l') (rs : same M n r r') (zs : same M n z z') (as' : same M n a a') :
    ObservedGameInputs M π l r z a n ↔ ObservedGameInputs M π l' r' z' a' n := by
  unfold ObservedGameInputs
  refine forall_congr' fun k => forall_congr' fun b =>
    imp_congr_right fun kn => imp_congr_right fun bn => ?_
  exact and_congr (imp_congr_right (fun _ => iff_congr (ls _ kn) (as' _ bn)))
    (and_congr (imp_congr_right (fun _ => iff_congr (rs _ kn) (as' _ bn)))
      (imp_congr_right (fun _ => iff_congr (zs _ kn) (as' _ bn))))

end IU13B1.NativeProjection
