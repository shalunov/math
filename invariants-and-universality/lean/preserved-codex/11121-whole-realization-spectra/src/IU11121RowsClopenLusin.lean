import IU11121RowsEventBudget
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
variable {R : V.obj} {side : Bool}

def ClopenOn (V : ZFCModel.{0}) (J S a : V.obj) :=
  ∃ K, FiniteSubset V.toSets K J ∧ Controls V S a K

theorem clopen_lusin (std : StandardApp V) (P : Data V J Z b c g μ)
    (sm : V.AtMost A V.omega) (sub : V.sub A b) (pos : IU11121.Positive V.toSets b μ S) :
    ∃ H, V.sub H S ∧ ProductClosed V Z c H ∧ IU11121.Positive V.toSets b μ H ∧
      ∀ a, V.mem a A → ClopenOn V J H a := by
  obtain ⟨m,hm,big⟩ := mass_grid P pos 3
  obtain ⟨d,dy⟩ := IU11122.make_dyadic V
  obtain ⟨f,mf,budget,init,off⟩ := event_budget std P sm sub dy m
  obtain ⟨U,mu,u⟩ := union_event P.probability.1 mf
  have small := IU11122.budgeted_event_union P.probability mf dy budget hm init u
  have ub : cost V μ U m ≤ 1 := by
    apply le_of_not_gt
    intro gt
    exact small (fraction_lower (P.cut mu) ProductSpace.N.one_pos hm hm
      (mul_lt_mul_of_pos_right gt hm))
  obtain ⟨D,df⟩ := difference V.laws S U
  have dp : IU11121.Positive V.toSets b μ D := by
    refine ⟨P.diff pos.1 mu df,?_⟩
    intro nul
    obtain ⟨X,mx⟩ := intersection V.laws S U
    have ex := P.cap pos.1 mu mx
    have cd : cost V μ D m = 0 := by unfold cost;rw [nul];exact idx_zero V hm (zero_cut V)
    have lo := (sum_grid (P.cut ex) (P.cut (P.diff pos.1 mu df)) (P.cut pos.1)
      (P.additive ex (P.diff pos.1 mu df) (fun z h k => ((df _).mp k).2 ((mx _).mp h).2)
        (pieces_union mx df)) hm).2
    have xu := P.cm ex mu (fun _ t => ((mx _).mp t).2) hm
    apply big.not_ge
    calc
      _ ≤ cost V μ X m + cost V μ D m + 2 := lo
      _ ≤ 1 + cost V μ D m + 2 := add_le_add_left (add_le_add_left (xu.trans ub) _) _
      _ = _ := by rw [cd];ring
  obtain ⟨H,cl,hd,ph⟩ := compact_part P dp
  have dn (z) (mz : V.mem z H) := (df _).mp (hd _ mz)
  refine ⟨H,fun z m => (dn z m).1,cl,ph,?_⟩
  intro a ma
  obtain ⟨n,D,mn,md,h⟩ := off a ma
  obtain ⟨_,K,fk,ctrl⟩ := (P.led.1 _).mp md
  refine ⟨K,fk,?_⟩
  intro x y hx hy same
  have t (z) (m : V.mem z H) := h z (fun a => (dn z m).2 ((u _).mpr ⟨n,mn,a⟩))
  exact (t _ hx).trans ((ctrl x y (P.sub ph.1 _ hx) (P.sub ph.1 _ hy) same).trans (t _ hy).symm)

end
end IU11121.Spectra.FreshRows
