import IU13BNativeRule5TestTruth
import IU13BNativeRule5SyntaxStock
import IU13BNativeRule5OriginalRegistry
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 24000000
open IU16410 IU16410.ZFCModel IU13B1.Large
namespace IU13B1.RankClock.Rule5
variable {V : ZFCModel.{0}}

/-- Select above all three local syntax constants at once. -/
theorem compiler_cutoff {δ H Par Var EncName ζ : V.obj}
    (d : Inaccessible V δ) (h : levels V δ H) (zd : V.mem ζ δ)
    (pr : V.mem Par (V.app H δ)) (vr : V.mem Var (V.app H δ))
    (er : V.mem EncName (V.app H δ)) :
    ∃ r, V.mem r δ ∧ ∀ τ, V.mem τ δ → V.mem r τ →
      V.mem ζ τ ∧ V.mem Par (V.app H τ) ∧ V.mem Var (V.app H τ) ∧ V.mem EncName (V.app H τ) := by
  have union := rank_union_mem d h (rank_pair_mem d h (rank_pair_mem d h pr vr) (rank_pair_mem d h er er))
  obtain ⟨b,bd,fits⟩ := (h.2 _ (at_top _ _) _).mp union
  obtain ⟨r,rd,zr,br⟩ := IU13B1.Dom.above_both d zd bd
  refine ⟨r,rd,?_⟩
  intro τ td rt
  have o := ord_mem d.1.1 td
  have inc := h.mono d.1.1 (below_top td) (o.1 _ rt _ br)
  have l := (V.laws.pair_spec (V.pair Par Var) (V.pair EncName EncName) (V.pair Par Var)).mpr (.inl rfl)
  have r := (V.laws.pair_spec (V.pair Par Var) (V.pair EncName EncName) (V.pair EncName EncName)).mpr (.inr rfl)
  refine ⟨o.1 _ rt _ zr,inc _ (fits _ ?_),inc _ (fits _ ?_),inc _ (fits _ ?_)⟩
  · exact (V.laws.union_spec _ _).mpr ⟨_,l,(V.laws.pair_spec _ _ _).mpr (.inl rfl)⟩
  · exact (V.laws.union_spec _ _).mpr ⟨_,l,(V.laws.pair_spec _ _ _).mpr (.inr rfl)⟩
  · exact (V.laws.union_spec _ _).mpr ⟨_,r,(V.laws.pair_spec _ _ _).mpr (.inl rfl)⟩

end IU13B1.RankClock.Rule5
