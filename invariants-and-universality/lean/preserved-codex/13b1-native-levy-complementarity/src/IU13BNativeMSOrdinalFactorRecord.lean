import IU13BNativeMSOrdinalPowerBank

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 6000000

open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU13B2.Dyadic.InternalTree.Loom
namespace IU13B1.Large
variable {M : ZFCModel.{0}}

/-- Exact graph-only formulation of an ordinal factor map. -/
def NativeOrdinalFactorRecord (M : ZFCModel.{0}) (B' T T' L L' p J : M.obj) : Prop :=
  M.Map J T T' ∧
    (∀ f f' a b, M.atPair L f a → M.atPair L' f' b → PullFunction M B' p f f' →
      M.atPair J a b) ∧
    (∀ a b x y, M.atPair J a x → M.atPair J b y → (M.mem x y ↔ M.mem a b))

theorem native_ordinal_factor_record_definable (M : ZFCModel.{0})
    (b t u l k p j : Nat) :
    M.D (fun s => NativeOrdinalFactorRecord M (s b) (s t) (s u) (s l) (s k) (s p) (s j)) := by
  unfold NativeOrdinalFactorRecord PullFunction
  sets16410

theorem native_ordinal_factor_record_actual {B B' U U' α F F' T T' L L' p : M.obj}
    (a : OrdPowerPresentation M B U α F T L)
    (b : OrdPowerPresentation M B' U' α F' T' L')
    (pm : M.Map p B' B) (h : MeasuresBy M B' B U' U p)
    (u : PowerFilter M B U) (u' : PowerFilter M B' U')
    (sc : ∀ X, M.mem X U → M.sub X B) (sc' : ∀ X, M.mem X U' → M.sub X B') :
    ∃ J, NativeOrdinalFactorRecord M B' T T' L L' p J := by
  obtain ⟨J,j,read,lt⟩ := ordinal_power_factor a b pm h u u' sc sc'
  refine ⟨J,j,?_,?_⟩
  · intro f f' x y fx fy q
    have xF := (pair_domain a.rank fx).1
    have yF := (pair_domain b.rank fy).1
    have e := read _ _ xF yF q
    rw [map_at a.rank fx,map_at b.rank fy] at e
    exact e ▸ (j.2 _ (pair_domain a.rank fx).2).2
  · intro x y u v xu yv
    have ord := lt _ _ (pair_domain j xu).1 (pair_domain j yv).1
    rwa [map_at j xu,map_at j yv] at ord

theorem native_ordinal_factor_record_unique {B B' U U' α F F' T T' L L' p J J' : M.obj}
    (a : OrdPowerPresentation M B U α F T L)
    (b : OrdPowerPresentation M B' U' α F' T' L')
    (pm : M.Map p B' B)
    (j : NativeOrdinalFactorRecord M B' T T' L L' p J)
    (j' : NativeOrdinalFactorRecord M B' T T' L L' p J') :
    J = J' := by
  apply model_word_eq_of_eval j.1 j'.1
  intro x xt
  obtain ⟨f,fF,fx⟩ := a.onto _ xt
  have fm := (a.maps _).mp fF
  obtain ⟨f',f'M,read⟩ := internal_map_compose pm fm
  have f'F := (b.maps _).mpr f'M
  have pf := (def_pull_function_iff pm fm f'M).mpr read
  have r : M.atPair L f x := fx ▸ (a.rank.2 _ fF).2
  exact (map_at j.1 (j.2.1 _ _ _ _ r (b.rank.2 _ f'F).2 pf)).trans
    (map_at j'.1 (j'.2.1 _ _ _ _ r (b.rank.2 _ f'F).2 pf)).symm

end IU13B1.Large
