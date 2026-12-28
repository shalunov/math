import IU13BNativeMSSuccessor
import RelayExtenderSupportFamilyNative

namespace IU13B1.Large
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU13B2.Dyadic.InternalTree.Loom
variable {M : ZFCModel.{0}}

def FiniteSuccSpec (M : ZFCModel.{0}) (n U μ X ν : M.obj) :=
  ∀ D, M.mem D ν ↔ M.sub D X ∧ LargePred M μ (fun a =>
    LargePred M U (fun b => ∃ t, M.mem t D ∧ AppendAt M n a b t))

def FiniteMeasureStep (M : ZFCModel.{0}) (k U x y : M.obj) :=
  ∃ n n' μ ν X, n' = M.succ n ∧ x = M.ordered n μ ∧ y = M.ordered n' ν ∧
    SupportStock M n' k X ∧ FiniteSuccSpec M n U μ X ν

theorem finite_measure_step_function {k U P S : M.obj}
    (hP : M.Product M.omega k P)
    (hS : M.Product M.omega (M.power (M.power (M.power P))) S) :
    ∃ F, M.Map F S S ∧
      ∀ x, M.mem x S → FiniteMeasureStep M k U x (M.app F x) := by
  obtain ⟨F,hF⟩ := M.relate S S (push k (M.env U))
    (fun q => FiniteMeasureStep M (q 2) (q 3) (q 0) (q 1))
    (by unfold FiniteMeasureStep SupportStock SupportMap FiniteSuccSpec LargePred AppendAt; sets16410)
  change M.Rel S S F (FiniteMeasureStep M k U) at hF
  obtain ⟨mF,eF⟩ := hF.map (by
    intro x hx
    obtain ⟨n,μ,hn,_,rfl⟩ := (hS _).mp hx
    obtain ⟨X,ν,hX,spec⟩ := finite_measure_succ_object M n k U μ
    have nn := M.laws.infinity.1.2 _ hn
    have support : M.sub X (M.power P) := by
      intro t ht
      refine (M.laws.power_spec _ _).mpr (fun z hz => ?_)
      obtain ⟨i,j,hi,hj,rfl⟩ := (supportMap_iff.mpr ((hX _).mp ht)).1 _ hz
      exact (hP _).mpr ⟨_,_,M.omega_ord.1 _ nn _ hi,hj,rfl⟩
    have in_bound : M.mem ν (M.power (M.power (M.power P))) := by
      refine (M.laws.power_spec _ _).mpr (fun D hD => ?_)
      exact (M.laws.power_spec _ _).mpr (fun t ht => support _ (((spec D).mp hD).1 _ ht))
    refine ⟨M.ordered (M.succ n) ν,(hS _).mpr ⟨_,_,nn,in_bound,rfl⟩,
      ⟨n,_,μ,ν,X,rfl,rfl,rfl,fun w => (hX w).trans supportMap_iff.symm,spec⟩,?_⟩
    rintro y' _ ⟨j,j',μ',ν',X',rfl,eq,rfl,hX',s'⟩
    obtain ⟨rfl,rfl⟩ := ordered_inj (M := M) eq
    have ex : X' = X := M.laws.ext _ _ (fun z => (hX' z).trans (supportMap_iff.trans ((hX z).symm)))
    subst X'
    have ev : ν' = ν := M.laws.ext _ _ (fun D => (s' D).trans ((spec D).symm))
    exact congrArg (M.ordered (M.succ n)) ev)
  exact ⟨F,mF,eF⟩

end IU13B1.Large
