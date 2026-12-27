import OmittedBanach1796

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 24000000
set_option maxRecDepth 8000

namespace IU1796.Lower
open IU16410 IU16410.ZFCModel IU16410.SINMetric IU16411 IU1796.Ground IU1796.History Classical
variable {M : ZFCModel.{0}} {X k : M.obj}
variable {T U P W B n q r b D i : M.obj} {s : ScalarSystem M} {o : Curve s} {c : AxisField s}

variable {S A f m R t Y : M.obj}

def LinearUniversal (s : ScalarSystem M) (S A f m P t : M.obj) :=
  ∃ H : GroupCode M, ∃ θ e, EligibleReal s S A f m P t H θ e ∧
    ∀ (G : GroupCode M) τ d, EligibleReal s S A f m P t G τ d →
      ∃ i, LinearSubspace G H S τ θ d e i

def LinearExact (s : ScalarSystem M) (S A f m P t : M.obj) :=
  (∃ Y, M.Equinum Y (M.power M.K) ∧ BanachList s S A f m P t Y ∧ LinearList s S A f m P t Y) ∧
    (∀ Z, LinearList s S A f m P t Z → M.AtMost (M.power M.K) Z) ∧
    ¬ LinearUniversal s S A f m P t

theorem real_single_host (h : RealUniversal s S A f m P t) :
    LinearUniversal s S A f m P t := by
  obtain ⟨H,θ,e,_,_,n,y,_,_,_,_,z,j,k⟩ := h
  refine ⟨_,_,_,⟨n,y,z,j⟩,?_⟩
  rintro G τ d ⟨u,_,den,test⟩
  obtain ⟨i,a,_⟩ := k G τ d u den test
  exact ⟨i,a.subspace G H⟩

theorem linear_exact (up : ∃ Y, M.AtMost Y (M.power M.K) ∧
    BanachList s S A f m P t Y ∧ LinearList s S A f m P t Y)
    (lo : ∀ Z, LinearList s S A f m P t Z → M.AtMost (M.power M.K) Z) :
    LinearExact s S A f m P t := by
  obtain ⟨Y,size,list,linear⟩ := up
  refine ⟨⟨Y,antisymm size (lo _ linear),list,linear⟩,lo,?_⟩
  rintro ⟨H,τ,d,h,k⟩
  let y := recordAt H τ d
  have l : LinearList s S A f m P t (M.singleton y) := by
    refine ⟨fun _ z => ⟨H,τ,d,(singleton_read _ _ _).mp z,h⟩,?_⟩
    intro G σ b g
    obtain ⟨i,j⟩ := k G σ b g
    exact ⟨H,τ,d,i,(singleton_read _ _ _).mpr rfl,j⟩
  exact no_power_injection M _ (ZFCModel.trans (lo _ l)
    (ZFCModel.trans (single_bound M.laws.infinity.1.1) (omega_le M.laws.K_spec.1)))

end IU1796.Lower
