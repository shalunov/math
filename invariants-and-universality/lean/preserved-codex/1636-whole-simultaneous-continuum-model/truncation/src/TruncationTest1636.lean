import TruncationClip1636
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
  {X Y Z A B C D S T R k K o p q r a b f i j x y t : V.obj}
namespace Interval
open IU1634.Native.Palette (pair_of)
open Face (Within)
variable {U W F L M H I J E w z n m d e : V.obj}
namespace Truncation
open IU16410 (Sets GroupCode Point DG)
open scoped Classical
open BorelHosts (Reads Family Event)
open Discrete (Bits Standard constant)
variable {𝒳 : Type} {𝒞 : V.Ctx 𝒳}
variable {α β γ : V.obj → V.obj} {δ : V.obj → V.obj → V.obj}
variable {ρ σ : V.obj → Prop} {ψ : V.obj → V.obj → Prop}
open Charts Sparse Fold Exponents
variable {G H D' : GroupCode V}
variable {P' : Presentation V X} {Q' : Presentation V Y} {R' : Presentation V U}
open Cyclic
variable {C : Circle V} {n' j' : V.N}
variable {x' y' : Point G} {z' : Point H}  {i' k' : V.N}
variable {P₁ : Presentation V G.carrier} {P₂ : Presentation V H.carrier}
  {P₃ : Presentation V D'.carrier} {g h u v : V.obj}
open scoped commutatorElement
open Cosets
variable {T' W' : GroupCode V} {D : GroupCode V}
variable {b' : Bilinear G G D} {u' v' w' : Point D}
variable {L' : Cube D G.carrier} {m' : Bilinear G G D}
open Heisenberg
variable {K' : Point G → Prop} {r' : Restriction K' H} {C' : Cube D V.omega}
variable {w' : Bilinear G H D}
open Residue (multiples)
open Summands (Compatible)
variable {q' : Cosets.Quot (multiples G (n'*n')) H} {b : Point H}
variable {B' : Sparse.Sum G I} {M' : Matrix I I G G D}
variable {P₀ : Presentation V I} {P₄ : Presentation V D.carrier}

theorem event (m : M'.Borel P₀ P₀ P₁ P₁ P₄) (u : V.AtMost G.carrier V.omega)
    (n : V.N) (a : Family V Z A) (i : P₀.Plot Z A α) (j : P₀.Plot Z A β) :
    Event V Z A (fun t => Safe M' n (α t) (β t)) := by
  let p (z t : V.obj) := power (Heisenberg.left G z) n = 1 →
    power (Heisenberg.right G z) n = 1 →
      M'.val (α t) (β t) (Heisenberg.left G z) (Heisenberg.right G z) = 1
  have f : Internal2 V p := fun z t =>
    (IU16410.DP.eqG (internal_power (leftD z) (DN.const _ _)) (DG.const _ _)).imp
      ((IU16410.DP.eqG (internal_power (rightD z) (DN.const _ _)) (DG.const _ _)).imp
        (IU16410.DP.eqG (M'.df (i.1 t) (j.1 t) (leftD z) (rightD z)) (DG.const _ _)))
  have e (z : V.obj) (_ : V.mem z (cross V G.carrier G.carrier)) : Event V Z A (p z) := by
    by_cases x : power (Heisenberg.left G z) n = 1
    · by_cases y : power (Heisenberg.right G z) n = 1
      · simp only [p,x,y,forall_const]
        exact Palette.eq_point a (m a i j (P₁.const a (Point.mem _)) (P₁.const a (Point.mem _)))
          (P₄.const a D.unit_mem)
      exact (constant a True).congr fun _ _ =>
        ⟨fun _ _ w => (y w).elim,fun _ => True.intro⟩
    exact (constant a True).congr fun _ _ => ⟨fun _ w => (x w).elim,fun _ => True.intro⟩
  refine (a.every (Palette.count u u) f e).congr ?_
  intro t _
  constructor
  · intro h x y
    simpa only [p,wrap_left,wrap_right] using h _ (member x y)
  intro h z _
  exact h _ _

theorem borel (m : M'.Borel P₀ P₀ P₁ P₁ P₄) (u : V.AtMost G.carrier V.omega)
    (n : V.N) : (matrix M' n).Borel P₀ P₀ P₁ P₁ P₄ := by
  intro Z A i j x y a c d h k
  change P₄.Plot Z A (fun t => (clip M' n (i t) (j t) (x t) (y t)).v)
  have l : InternalFn V (fun t => (clip M' n (i t) (j t) (x t) (y t)).v) :=
    fun t => (clipD _ (DN.const _ _) (c.1 t) (d.1 t) (h.dg t) (k.dg t)).val
  simp only [clip,apply_ite Point.v] at l ⊢
  exact choose_plot _ a (event m u n a c d) l (m a c d h k) (P₄.const a D.unit_mem)

end Truncation
end Interval
end IU1636.Relative
