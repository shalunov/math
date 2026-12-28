import ExponentsTree1636
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3500000
noncomputable section
namespace IU1636.Relative
open IU16410 (ZFCModel ordered_inj)
open IU16410.CohenRealization IU16410.ZFCModel IU11121.Forcing
open IU16410.Construct (join join_iff join_bound collect collect_df collect_iff)
open IU1634 IU1634.Native IU1634.Native.Lock IU1634.Native.Canvas
open IU1634.Native.Canvas.System
open IU1634.Native.Face (totalize)
variable {V : ZFCModel.{0}} {P Q : Poset V} {G : Set V.obj}
  {X Y Z A B C D S T R k K o p q r a b f l i j x y t : V.obj}
namespace Interval
open IU1634.Native.Palette (pair_of)
open Face (Within)
variable {U W F L M H I J E u w z n m d e : V.obj}
namespace Exponents
open Multiplication Language Expansion
open IU16410 (Sets GroupCode Point DG)
open scoped Classical
variable {G H : GroupCode V} {𝒳 : Type} {𝒞 : V.Ctx 𝒳}
variable {a' b' c' x' y' : Point G} {i' j' k' l' : V.N}
variable {R' S' : Point G → Point H → Prop} {u' v' z' : Point H}
variable {base valid clean : Point G → Point H → Prop}
variable {D' : Tree V} {T' : Circle V} {C' : Cube T'.G D'.nodes} {L' : Paths G}

def Quiet {K : GroupCode V} (L : Paths G) (C : Cube K D'.nodes) (x : Point G) (y : Point C.H) :=
  ∃ k : V.N, ∀ n : V.N, k ≤ n → C.get y (L.path x n) = 1

variable {K' : GroupCode V} {C : Cube K' D'.nodes}

theorem path_mem (D : Tree V) (L : Paths G) (x : Point G) (n : V.N) :
    V.mem (L.path x n) D.nodes := D.has _ n

theorem quietD (L : Paths G) (C : Cube K' D'.nodes) : Formula (Quiet L C) := by
  intro _ _ a b u v
  unfold Quiet
  apply DP.exN
  apply DP.allN
  apply DP.imp (by expo1636)
  exact IU16410.DP.eqG (C.df v.up.up (L.df u.up.up (DN.read (DF.here _)))) (DG.const _ _)

namespace Quiet
variable {x : Point G} {a b : Point C.H} {L : Paths G}

theorem one (L : Paths G) (C : Cube K' D'.nodes) (x : Point G) : Quiet L C x 1 :=
  ⟨0,fun _ _ => C.one (path_mem D' L x _)⟩

theorem times (u : Quiet L C x a) (v : Quiet L C x b) : Quiet L C x (a*b) := by
  obtain ⟨i,p⟩ := u
  obtain ⟨j,q⟩ := v
  refine ⟨max i j,fun n e => ?_⟩
  rw [C.times (path_mem D' L x n),p n (le_trans (le_max_left _ _) e),
    q n (le_trans (le_max_right _ _) e),one_mul]

theorem inverse (u : Quiet L C x a) : Quiet L C x a⁻¹ := by
  obtain ⟨i,p⟩ := u
  exact ⟨i,fun n e => by rw [C.inverse (path_mem D' L x n),p _ e,inv_one]⟩

theorem pow (u : Quiet L C x a) (d : V.N) : Quiet L C x (power a d) := by
  obtain ⟨i,p⟩ := u
  exact ⟨i,fun n e => by rw [C.repeat_at (path_mem D' L x n),p _ e,unit]⟩

theorem with_delta (u : Quiet L C x a) (i j : V.N) : Quiet L C x (delta a i j) :=
  (u.pow i).times (u.pow j).inverse

theorem cancel (u : Quiet L C x (a*b)) (v : Quiet L C x b) : Quiet L C x a := by
  have e := u.times v.inverse
  rwa [mul_inv_cancel_right] at e

theorem follows (u : Quiet L C x a)
    (e : ∀ t, V.mem t D'.nodes → C.get a t = 1 → C.get b t = 1) : Quiet L C x b := by
  obtain ⟨i,p⟩ := u
  exact ⟨i,fun n f => e _ (path_mem _ _ _ _) (p n f)⟩
end Quiet

end Exponents
end Interval
end IU1636.Relative
