import EssentialAxes1636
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
namespace Essential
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
open TorsionPairs (Tor tor)
variable {B' : Sparse.Sum G I} {p' : Presentation V D.carrier} {i₁ i₂ i₃ : V.N}
open TorsionPairs (All)
open Rational (Clear through div_sum proj powers kernel equalizer)
variable {B₁ : Sparse.Sum C.G I} {T₁ : Circle V} {B₂ : Sparse.Sum T₁.G I}

theorem separates (B : Sparse.Sum C.G (V.power V.omega)) (g : Abelian G)
    (l : V.AtMost G.carrier (V.power V.omega)) :
    ∃ p : Arrow G B.H, ∀ x, Tor x → p.val x = 1 → x=1 := by
  obtain ⟨I,s,t,a,h⟩ := maximal g
  obtain ⟨c,u⟩ := marks C s t
  obtain ⟨R⟩ := direct_sum C.swap I
  obtain ⟨p,m⟩ := forward R g a (φ:=Residue.read C.G c)
    (fun x => Residue.readD (DF.const _ _) x) u
  obtain ⟨D,_,b,v,_,k⟩ := Palette.divisible_output V
  obtain ⟨_,j,e⟩ := k G g l
  let f := Arrow.ofMap j
  have i : Function.Injective f.val := fun x y z => Point.ext (e _ _ x.mem y.mem (congrArg Point.v z))
  obtain ⟨q,o⟩ := back R b v f i (φ:=Residue.read C.G c)
    (fun x => Residue.readD (DF.const _ _) x) u
  have z : Included (Hull (part G I)) (fun x => q.val (p.val x) = f.val x) :=
    hull_le (equalizer (Summands.compose p q) f) (fun x r => by rw [m x r,o x r])
  obtain ⟨_,d,w⟩ := IU16410.ZFCModel.trans (sub_bound s) l
  obtain ⟨r,ri,_⟩ := Palette.relabel R B d w
  refine ⟨Summands.compose p r,?_⟩
  intro x y e
  have b : p.val x = 1 := ri (e.trans r.one.symm)
  by_contra n
  obtain ⟨j,a,o⟩ := h _ y n
  have m := z _ a
  dsimp only at m
  rw [p.pow,b,Exponents.unit,q.one,←f.one] at m
  exact o (i m.symm)

theorem into (B : Sparse.Sum C.G (V.power V.omega)) (g : Abelian G)
    (l : V.AtMost G.carrier (V.power V.omega)) (t : All G) :
    ∃ p : Arrow G B.H, Function.Injective p.val := by
  obtain ⟨p,e⟩ := separates B g l
  refine ⟨p,?_⟩
  intro x y a
  exact mul_inv_eq_one.mp (e _ (t _) (by rw [p.times,p.inverse,a,mul_inv_cancel]))

theorem all_circle (C : Circle V) : All C.G := by
  intro x
  obtain ⟨a,p,h,v⟩ := C.repr x
  have t : x = C.mark a p h := Point.ext v
  refine ⟨_,h,?_⟩
  rw [t,C.repeat_mark]
  exact Point.ext ((multiple_zero _ p h).trans C.unit.symm)

theorem all_sum (B : Sparse.Sum C.G I) : All B.H := by
  have b := tor B.abelian
  intro z
  exact Fold.generate B b.1 b.one (fun i _ _ h x => b.times h
    (TorsionPairs.tor_map (B.axis i) (all_circle C x))) (B.bound z) z (fun _ h => h)
end Essential
end Interval
end IU1636.Relative
