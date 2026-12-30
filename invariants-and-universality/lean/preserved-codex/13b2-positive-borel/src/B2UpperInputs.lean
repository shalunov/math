import B2RankParameters
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 13000000
open IU16410 IU16410.ZFCModel IU11121.Forcing IU11121.Extension IU13B2.Dyadic.Cross
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {O : IU11121.Forcing.Order V.toSets} {S : Set V.obj}
variable {B x y a b c u v k X Y T f α β γ τ ρ ξ : V.obj}
variable {M : Presentation O} {g : Generic O S}
variable {s t : Nat → V.obj}
open IU16410.ZFCModel.Bank13B2 StemCode Rise
variable {π A U D H L R Q K Z P F N W : V.obj}

variable {i j n d e y₀ y₁ D₀ D₁ J δ : V.obj} {r : Bool}
variable {I E G σ μ ℬ ℛ χ Z₀ Δ : V.obj}
open IU13B1.Large
variable {κ ξ₀ ν₀ Y₀ Z₁ D₂ R₀ J₀ P₀ e₀ : V.obj}

def preparedRank (V : ZFCModel.{0}) (δ κ : V.obj)
    (a : Inaccessible V κ) (b : V.mem δ κ) :=
  ∃ H, ∃ v : levels V κ H,
    let d : (rankModel a v).obj := ⟨δ,v.ordinals a.1.1 (at_top _ _) _ b⟩
    Woodin (rankModel a v) d ∧ rankParameters a v

theorem omegaOneGood.inaccessible_cut (h : omegaOneGood V κ)
    (w : Woodin V δ) (a : Inaccessible V κ) (b : V.mem δ κ) : preparedRank V δ κ a b := by
  obtain ⟨H,v⟩ := levels.exists_of_ordinal a.1.1
  exact ⟨H,v,woodin_in_actual_rank a v b w,h.parameters a v⟩

theorem sizeKappaGood.inaccessible_cut (h : sizeKappaGood V κ)
    (w : Woodin V δ) (a : Inaccessible V κ) (b : V.mem δ κ) : preparedRank V δ κ a b :=
  (h.above_woodin a.1 w b).inaccessible_cut w a b

theorem upper_cut_inputs
    (s : IU16410.Consistent (fun M => ∃ δ κ, Woodin M δ ∧ M.mem δ κ ∧ Inaccessible M κ ∧
      (omegaOneGood M κ ∨ sizeKappaGood M κ))) :
    ∃ V : ZFCModel.{0}, ∃ δ κ, ∃ a : Inaccessible V κ, ∃ b : V.mem δ κ,
      Woodin V δ ∧ preparedRank V δ κ a b := by
  obtain ⟨V,δ,κ,w,b,a,l⟩ := s
  exact ⟨V,δ,κ,a,b,w,l.elim (fun h => h.inaccessible_cut w a b)
    (fun h => h.inaccessible_cut w a b)⟩


end IU13B2.Dyadic.InternalTree.Loom
