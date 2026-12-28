import ExpandInterpolate1636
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
namespace Expand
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
open Cyclic (Basis whole hull_le)
open Summands (Compatible)
open Signs (put read_put kept putD act actD active codes save saved recover)
variable {φ ψ τ : Point C.H → Point D}
variable {Q : Cube D C.H.carrier}
open Signs (turn swap read_swap Alternating)
open Heisenberg (before)
variable {f : V.obj} {W : Signs.Operator C B}

structure Ranks (G : GroupCode V) (f : V.obj) : Prop where
  trich : ∀ x y : Point G, x = y ∨ before f x y ∨ before f y x
  trans : ∀ x y z : Point G, before f x y → before f y z → before f x z
  strict : ∀ x : Point G, ¬before f x x

theorem ranks (u : V.AtMost G.carrier V.omegaTwo) : ∃ f, Ranks G f := by
  obtain ⟨f,m,p⟩ := u
  refine ⟨f,?_,?_,fun x => IU16410.not_self V _⟩
  · intro x y
    rcases (inf_two V).1.1.2.2 _ _ (ev_mem m x.mem) (ev_mem m y.mem) with a|a|a
    · exact .inl (Point.ext (ev_inj m p x.mem y.mem a))
    · exact .inr (.inl a)
    exact .inr (.inr a)
  intro x y z b a
  exact (inf_two V).1.1.2.1 _ (ev_mem m z.mem) _ a _ b

def Peak (C : Cube G V.omega) (f : V.obj) (x : Point C.H) (k i : V.N) :=
  ∀ j, j ≤ k → j ≠ i → before f (atN C x j) (atN C x i)

def Tail (C : Cube G V.omega) (f : V.obj) (n : V.N) (x : Point C.H) (k : V.N) :=
  ∀ j, k ≤ j → j ≤ n → Peak C f x j j

theorem peakD {x : 𝒳 → Point C.H} {k i : 𝒳 → V.N} (a : DG 𝒞 x) (u : DN 𝒞 k) (b : DN 𝒞 i) :
    DP 𝒞 (fun z => Peak C f (x z) (k z) (i z)) := by
  apply DP.allN
  apply DP.imp (DP.leN (DN.read (DF.here _)) u.up)
  apply DP.imp (DP.eqN (DN.read (DF.here _)) b.up).neg
  exact DP.mem ((DF.const _ f).ev (C.df a.up (DN.read (DF.here _))).val)
    ((DF.const _ f).ev (C.df a.up b.up).val)

theorem tailD {x : 𝒳 → Point C.H} {k : 𝒳 → V.N} (a : DG 𝒞 x) (u : DN 𝒞 k) :
    DP 𝒞 (fun z => Tail C f n (x z) (k z)) := by
  apply DP.allN
  apply DP.imp (DP.leN u.up (DN.read (DF.here _)))
  apply DP.imp (DP.leN (DN.read (DF.here _)) (DN.const _ n))
  exact peakD a.up (DN.read (DF.here _)) (DN.read (DF.here _))

theorem only_peak (r : Ranks G f) (a : i ≤ k) (b : j ≤ k)
    (u : Peak C f x k i) (v : Peak C f x k j) : i=j := by
  by_contra e
  exact r.strict _ (r.trans _ _ _ (u j b (Ne.symm e)) (v i a e))

end Expand
end Interval
end IU1636.Relative
