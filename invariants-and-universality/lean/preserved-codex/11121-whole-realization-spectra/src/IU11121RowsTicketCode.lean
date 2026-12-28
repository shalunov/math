import IU11121RowsVolume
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

def weightBelow (V : ZFCModel.{0}) (X g : V.obj) : Iℕ V :=
  number V (below_exists V X g).choose * internalExp 2 (number V g)

theorem weight_read (read : BelowMask V X g Y) :
    weightBelow V X g = number V Y * internalExp 2 (number V g) := by
  have eq : (below_exists V X g).choose = Y :=
    V.laws.ext _ _ (fun z => ((below_exists V X g).choose_spec z).trans (read z).symm)
  unfold weightBelow
  rw [eq]

theorem weight_bound (mf : FiniteSet V m) (sp : Space V m F) (bf : FiniteSet V b)
    (ts : TicketSet V F b X) (ms : Mask V.toSets m g) :
    weightBelow V X g ≤ number V F * number V b :=
  ticket_volume mf sp bf ts ms (below_exists V X g).choose_spec

def NumberGraph (V : ZFCModel.{0}) (g n : V.obj) :=
  V.mem n V.omega ∧ V.Equinum g n

theorem number_graph (fg : FiniteSet V g) : NumberGraph V g n ↔ n = (number V g).val :=
  ⟨fun h => (count_eq_num fg h.1 h.2).symm, fun h => h.symm ▸ size_spec fg⟩

theorem dNumberGraph (V : ZFCModel.{0}) (g n : Nat) :
    V.D (fun z => NumberGraph V (z g) (z n)) :=
  (liftatom (tIndex V n) (tOmega V)).both (D.equi V g n)

theorem dBelowMask (V : ZFCModel.{0}) (X g Y : Nat) :
    V.D (fun z => BelowMask V (z X) (z g) (z Y)) := by
  unfold BelowMask
  sets16410

def WeightGraph (V : ZFCModel.{0}) (X g n w : V.obj) :=
  NumberGraph V g n ∧ ∃ Y y u, BelowMask V X g Y ∧ NumberGraph V Y y ∧
    powerNat V.toSets V.two n u ∧ NatMul V.toSets y u w

theorem dWeightGraph (V : ZFCModel.{0}) (X g n w : Nat) :
    V.D (fun z => WeightGraph V (z X) (z g) (z n) (z w)) := by
  unfold WeightGraph
  repeat' first | apply dNumberGraph | apply dBelowMask | apply liftpowerNat | apply tTwo | apply tIndex | apply codeNatMul | apply D.both | apply D.some

theorem weight_graph (fx : FiniteSet V X) (fg : FiniteSet V g) :
    WeightGraph V X g n w ↔ n = (number V g).val ∧ w = (weightBelow V X g).val := by
  constructor
  · rintro ⟨ng,Y,y,u,read,ny,ex,mul⟩
    have fy := fin_sub fx (show V.sub Y X from fun _ l => ((read _).mp l).1)
    rw [number_graph fg] at ng
    rw [number_graph fy] at ny
    subst n y
    rw [binary_power] at ex
    subst u
    rw [weight_read read]
    exact ⟨rfl,mul_iff.mp mul⟩
  rintro ⟨rfl,rfl⟩
  obtain ⟨Y,read⟩ := below_exists V X g
  have fy := fin_sub fx (show V.sub Y X from fun _ l => ((read _).mp l).1)
  rw [weight_read read]
  exact ⟨size_spec fg,Y,_,_,read,size_spec fy,binary_power.mpr rfl,mul_iff.mpr rfl⟩

end
end IU11121.Spectra.FreshRows
