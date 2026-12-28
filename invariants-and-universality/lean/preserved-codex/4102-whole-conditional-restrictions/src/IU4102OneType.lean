import IU4102PinnedSyntax

open IU16410 IU823FO IU4101ADRecoding IU4101ChartLift IU311Internal IU4101RawPayload
open IU4101BottomBoard IU4101ZeroPrefix Classical
noncomputable section
namespace IU4102.Native
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
attribute [local instance] instRosterMem
set_option maxHeartbeats 9000000
set_option maxRecDepth 9000
variable {X Y B T x y f g p q z₀ d v j k i a w I z o e N₀ h c₀ c₁ p₀ p₁ e₀ e₁ q₀ q₁ V₀ V₁ : M.obj}

def TypeBank (a L W X I z o N₀ F₀ t J z₀ k P : M.obj) (priv local₀ local₁ : Prop) : Prop :=
  ∃ i j c₀ c₁ p₀ p₁ q₀ q₁ e₀ e₁ V₀ V₁ D, IU4102.succ k i ∧ IU4102.succ i j ∧
    PairSide M.omega a L W k i j c₀ p₀ q₀ e₀ priv local₀ ∧
    PairSide M.omega a L W k i j c₁ p₁ q₁ e₁ True local₁ ∧
    OpenTypedChart M.omega a I z o N₀ X k i j c₀ c₁ p₀ p₁ q₀ q₁ e₀ e₁ V₀ V₁ ∧
    TestsNegative M.omega F₀ t J k V₀ V₁ D ∧ PinnedBottom z₀ k c₀ c₁ P V₀ V₁ D

theorem typeBankCode (a L W X I z o N₀ F₀ t J z₀ : M.obj) (priv local₀ local₁ : Prop)
    {k P : Γ → M.obj} (dk : V A k) (dP : V A P) :
    IU823FO.D A (fun u => TypeBank a L W X I z o N₀ F₀ t J z₀ (k u) (P u) priv local₀ local₁) := by
  unfold TypeBank
  apply IU823FO.D.ex
  apply IU823FO.D.ex
  apply IU823FO.D.ex
  apply IU823FO.D.ex
  apply IU823FO.D.ex
  apply IU823FO.D.ex
  apply IU823FO.D.ex
  apply IU823FO.D.ex
  apply IU823FO.D.ex
  apply IU823FO.D.ex
  apply IU823FO.D.ex
  apply IU823FO.D.ex
  apply IU823FO.D.ex
  let di := (V.last A).up.up.up.up.up.up.up.up.up.up.up.up
  let dj := (V.last A.up).up.up.up.up.up.up.up.up.up.up.up
  let dc₀ := (V.last A.up.up).up.up.up.up.up.up.up.up.up.up
  let dc₁ := (V.last A.up.up.up).up.up.up.up.up.up.up.up.up
  let dp₀ := (V.last A.up.up.up.up).up.up.up.up.up.up.up.up
  let dp₁ := (V.last A.up.up.up.up.up).up.up.up.up.up.up.up
  let dq₀ := (V.last A.up.up.up.up.up.up).up.up.up.up.up.up
  let dq₁ := (V.last A.up.up.up.up.up.up.up).up.up.up.up.up
  let de₀ := (V.last A.up.up.up.up.up.up.up.up).up.up.up.up
  let de₁ := (V.last A.up.up.up.up.up.up.up.up.up).up.up.up
  let dV₀ := (V.last A.up.up.up.up.up.up.up.up.up.up).up.up
  let dV₁ := (V.last A.up.up.up.up.up.up.up.up.up.up.up).up
  let dD := (V.last A.up.up.up.up.up.up.up.up.up.up.up.up)
  let uk := dk.up.up.up.up.up.up.up.up.up.up.up.up.up
  let uP := dP.up.up.up.up.up.up.up.up.up.up.up.up.up
  apply IU823FO.D.and (IU4101ActualRankQueries.succ_code uk di)
  apply IU823FO.D.and (IU4101ActualRankQueries.succ_code di dj)
  apply IU823FO.D.and (pairSideCode (V.const M.omega) (V.const a) (V.const L) (V.const W)
    uk di dj dc₀ dp₀ dq₀ de₀ priv local₀)
  apply IU823FO.D.and (pairSideCode (V.const M.omega) (V.const a) (V.const L) (V.const W)
    uk di dj dc₁ dp₁ dq₁ de₁ True local₁)
  apply IU823FO.D.and (openTypedChartCode (V.const M.omega) (V.const a) (V.const I)
    (V.const z) (V.const o) (V.const N₀) (V.const X) uk di dj dc₀ dc₁ dp₀ dp₁ dq₀ dq₁ de₀ de₁ dV₀ dV₁)
  exact (testsNegativeCode (V.const M.omega) (V.const F₀) (V.const t) (V.const J) uk dV₀ dV₁ dD).and
    (pinnedBottomCode (V.const z₀) uk dc₀ dc₁ uP dV₀ dV₁ dD)

#print axioms typeBankCode
end IU4102.Native
