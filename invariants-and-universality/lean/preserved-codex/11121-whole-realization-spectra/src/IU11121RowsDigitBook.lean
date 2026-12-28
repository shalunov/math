import IU11121RowsWordDecision
set_option maxHeartbeats 15000000
set_option maxRecDepth 5500
open IU16410 IU16410.ZFCModel
namespace IU11121.Spectra.FreshRows
open IU11121.ProductSpace IU11121.Extension IU11121.Forcing
open IU11121.Spectra.Recursive.Fresh
noncomputable section
variable {V : ZFCModel.{0}} {j k x y b c u v w a d e f g p q r t s i n l h z o m : V.obj}
variable {S T U A B C D E F G H I J K L X Y Z Q μ ν ρ : V.obj}
variable {W W' : ZFCModel.{0}} {R : RandomOver V W k} {R' : RandomOver V W' l}
variable {α β γ δ M : IU11121.ProductSpace.N V}

open IU11121.Spectra.Recursive
variable {A₁ B₁ C₁ x₁ y₁ v₁ : W.obj}
  {A₂ B₂ C₂ x₂ y₂ v₂ G₂ : W'.obj}


open IU11121.InternalTree
local notation "Iℕ" => IU11121.ProductSpace.N
variable {κ : Measured.Kind} {N Φ P : V.obj}
variable {π τ σ : V.obj}
variable {R : V.obj} {side : Bool}

def DigitBook (V : ZFCModel.{0}) (N d C : V.obj) :=
  V.Map d V.omega V.omega ∧ (∃ Z, V.Map C V.omega Z) ∧
  ∀ i, V.mem i V.omega → ∃ F, Space V (V.app d i) F ∧ V.Map (V.app C i) F (V.app N i) ∧
    V.InjOn (V.app C i) F ∧ V.Onto (V.app C i) F (V.app N i)

theorem digit_book (std : StandardApp V) (sc : Scale V.toSets Φ N) :
    ∃ d C, DigitBook V N d C := by
  obtain ⟨r,rr⟩ := V.relate V.omega V.omega (V.env N)
    (fun z => powerNat V.toSets V.two (z 1) (V.app (z 2) (z 0))) (by solveTree11121 std)
  obtain ⟨d,md,ev⟩ := select rr (by
    intro i mi
    obtain ⟨e,n,_,_,_,pw⟩ := (sc.2.2 _ mi).2.2.2
    exact ⟨_,pw.2.1,pw⟩)
  obtain ⟨s,rs⟩ := V.relate V.omega (tower V V.omega 6) (push N (V.env d))
    (fun z => ∃ F, (∀ x, V.mem x F ↔ V.Map x (V.app (z 3) (z 0)) V.two) ∧
      V.Map (z 1) F (V.app (z 2) (z 0)) ∧ V.InjOn (z 1) F ∧ V.Onto (z 1) F (V.app (z 2) (z 0)))
    (by unfold IU16410.Sets.InjOn IU16410.Sets.Onto; solveTree11121 std)
  obtain ⟨C,mC,hC⟩ := select rs (by
    intro i mi
    obtain ⟨two,di,ni,F,mF,t,mt,inj,onto⟩ := ev i mi
    refine ⟨t,?_,F,mF,mt,inj,onto⟩
    apply map_level (n:=3) mt
    · intro y my
      have m := (mF _).mp my
      exact map_level (n:=0) m (V.omega_ord.1 _ di) (fun _ l => V.omega_ord.1 _ two _ (m.2 _ l).1)
    intro y my
    exact tower_mono V.omega_ord.1 (by decide : 0 ≤ 3) _ (V.omega_ord.1 _ ni _ (mt.2 _ my).1))
  exact ⟨d,C,md,⟨_,mC⟩,hC⟩

def BitDomain (V : ZFCModel.{0}) (d a J : V.obj) :=
  ∀ z, V.mem z J ↔ ∃ i j, V.mem i a ∧ V.mem j (V.app d i) ∧ z = V.ordered i j

theorem bit_domain (std : StandardApp V) (md : V.Map d V.omega V.omega)
    (sub : V.sub a V.omega) : ∃ J, BitDomain V d a J := by
  obtain ⟨K,pr⟩ := V.cartesian V.omega V.omega
  obtain ⟨J,rd⟩ := V.cut K (push a (V.env d))
    (fun z => ∃ i j, V.mem i (z 1) ∧ V.mem j (V.app (z 2) i) ∧ z 0 = V.ordered i j)
    (by solveTree11121 std)
  refine ⟨J,fun z => (rd _).trans (and_iff_right_of_imp ?_)⟩
  rintro ⟨i,j,mi,mj,rfl⟩
  exact (pr _).mpr ⟨i,j,sub _ mi,V.omega_ord.1 _ (md.2 _ (sub _ mi)).1 _ mj,rfl⟩

end
end IU11121.Spectra.FreshRows
