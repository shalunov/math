import AdicSequences1636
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
namespace Adic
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
open TorsionPairs (Tor All tor)
variable {x y z : Point G} {i j n m : V.N}
variable {K : Point G → Prop}
open Residue (multiples)
open Rational (Clear)
open Summands (Compatible)
variable {q : Cosets.Quot (multiples G n) H} {F : Point H → Point D → Prop}
open Heisenberg (Exponent)
variable {R : Point G → Point H → Prop}
open Envelope (Cong congD)
open Normalized (Regular Internal)
variable {F : Factorial V} {B : Sparse.Sum G I} {P : Presentation V I}
  {Q : Presentation V B.H.carrier} {C : Cube G V.omega} {W : Presentation V C.H.carrier}
open Heisenberg (BorelSet)

def Coherent (F : Factorial V) (φ : V.N → Point G) :=
  ∀ i, Cong (F.val i) (φ i) (φ i.next)

def Threads (F : Factorial V) (C : Cube G V.omega) (x : Point C.H) :=
  Coherent F (atN C x)

theorem threads (F : Factorial V) (C : Cube G V.omega) (g : Abelian G) :
    Cyclic.Group (Threads F C) := by
  refine ⟨?_,?_,?_,?_⟩
  · intro _ _ _ x
    apply DP.allN
    exact congD (F.df (DN.read (DF.here _))) (C.df x.up (DN.read (DF.here _)))
      (C.df x.up (DN.read (DF.here _)).next)
  · intro i
    rw [atN,atN,C.one i.nat,C.one i.next.nat]
    exact Cong.refl _ _
  · intro x y a b i
    rw [atN,atN,C.times i.nat,C.times i.next.nat]
    exact Cong.times g (a i) (b i)
  intro x a i
  rw [atN,atN,C.inverse i.nat,C.inverse i.next.nat]
  exact Cong.inverse g (a i)

theorem equal_cut (d : Data P₁) (n : V.N) (x y : Point G) :
    d.selector.cut n x = d.selector.cut n y ↔ Cong n x y := by
  refine ⟨fun h => ?_,d.selector.constant _ _ _⟩
  have a := d.selector.same n x
  rw [h] at a
  exact Cong.trans d.abelian a (d.selector.same n y).symm

theorem congruent (d : Data P₁) {x y : V.obj → Point G} (a : Family V Z A)
    (b : Sample P₁ Z A x) (c : Sample P₁ Z A y) (n : V.N) :
    Event V Z A (fun t => Cong n (x t) (y t)) := by
  refine (P₁.equal_plot a (d.cut_plot n a b) (d.cut_plot n a c)).congr ?_
  intro t _
  exact Iff.trans ⟨Point.ext,congrArg Point.v⟩ (equal_cut d _ _ _)

theorem everyN {p : V.N → V.obj → Prop} (a : Family V Z A)
    (d : ∀ {𝒳 : Type} {𝒞 : V.Ctx 𝒳} {i : 𝒳 → V.N} {t}, DN 𝒞 i → DF 𝒞 t →
      DP 𝒞 (fun z => p (i z) (t z))) (h : ∀ i, Event V Z A (p i)) :
    Event V Z A (fun t => ∀ i, p i t) := by
  have e := a.every (L₀:=fun i => p (N.read V i)) (V.refl_bound V.omega)
    (fun i t => d (DN.read i) t) (fun _ _ => h _)
  exact e.congr fun _ _ => ⟨fun u i => by simpa only [N.read_val] using u i.val i.nat,
    fun u _ _ => u _⟩

theorem borel (d : Data P₁) : BorelSet (chart C P₁) (Threads F C) := by
  intro Z A x a h
  exact everyN (p:=fun i t => Cong (F.val i) (atN C (x t) i) (atN C (x t) i.next)) a
    (fun i t => congD (F.df i) (C.df (h.dg t) i) (C.df (h.dg t) i.next))
    (fun i => congruent d a (entry a h i) (entry a h i.next) _)

end Adic
end Interval
end IU1636.Relative
