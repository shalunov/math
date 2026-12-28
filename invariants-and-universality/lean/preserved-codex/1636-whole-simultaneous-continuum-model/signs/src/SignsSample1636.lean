import SignsGaps1636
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
namespace Signs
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
open Cyclic (Arrow part partD)
open Adic (atN chart SequenceD assemble assembleD at_assemble entry samples)
open Normalized (Internal Regular)
open Summands (compose)
variable {C : Cube G V.omega} {i' j' n m : V.N} {u w v l s : V.obj}
variable {P₁ : Presentation V G.carrier} {P₂ : Presentation V H.carrier}
variable {x' y' z' : Point G} {p' : Point C.H} {T : Closure.Self V}
variable {𝒟 : Type} {𝒲 : V.Ctx 𝒟}
open FiniteForm (Triple)
open Values (Linear)
variable {D E : GroupCode V} {B : Cube D V.omega} {L : Cube H V.omega}
variable {R : Presentation V D.carrier}
variable {i j k n m r s : V.N}
variable {x y z : Point C.H}
variable {f g : V.N → Point D}

theorem sample_ind {φ : V.N → V.obj → Point D} (n : V.N)
    (d : ∀ {𝒳 : Type} {𝒞 : V.Ctx 𝒳} {i : 𝒳 → V.N} {x : 𝒳 → V.obj},
      DN 𝒞 i → DF 𝒞 x → DG 𝒞 (fun z => φ (i z) (x z)))
    (b : Sample R Z A (φ 0))
    (e : ∀ k, k < n → Sample R Z A (φ k) → Sample R Z A (φ k.next)) :
    Sample R Z A (φ n) := by
  let E (m : V.N) := Signal V Z A R.K (fun t => R.put (φ m t).v)
  have h (m : V.N) (i : E m) : Sample R Z A (φ m) :=
    ⟨fun v => (d (DN.const _ _) v).val,fun _ _ => Point.mem _,i⟩
  apply h
  refine N.ind (P:=fun m => m ≤ n → E m) ?_ (fun _ => b.2.2) ?_ n le_rfl
  · unfold E Signal Event
    apply DP.imp (DP.leN (DN.read (DF.input V)) (DN.const _ _))
    apply DP.every
    apply DP.imp (by cells1634)
    apply DP.some
    apply DP.both (by cells1634)
    apply DP.every
    apply DP.imp (by cells1634)
    exact (DP.mem (DF.here _) DF.here1).iff (DP.mem DF.here2
      (R.encode (d (DN.read (DF.input V).up.up.up) (DF.here _)).val))
  intro k r t
  exact (e k (N.next_le_iff.mp t) (h k (r (N.next_le_iff.mp t).le))).2.2

theorem accum_plot (B : Cube D V.omega) {x : V.obj → Point B.H} (l : Law R)
    (a : Family V Z A) (d : InternalFn V (fun t => (x t).v))
    (h : ∀ k, k < n → Sample R Z A (fun t => atN B (x t) k)) :
    Sample R Z A (fun z => accum B (x z) n) := by
  apply sample_ind (φ:=fun i t => accum B (x t) i) n
    (fun i t => accumD B (show DG _ _ from d t) i)
  · simp only [initial]
    exact R.const a (Point.mem (1 : Point D))
  intro k r m
  simp only [more]
  exact l.mul a m (h _ r)

end Signs
end Interval
end IU1636.Relative
