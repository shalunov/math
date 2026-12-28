import OneCircleHost1636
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
namespace OneCircle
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
open Rational (Dual)
variable {L : Dual G H}
variable {B : Sparse.Sum G I} {F₁ : Sparse.Sum D I} {E : Entries G D}
  {Y₁ : Dual G B.H} {O₁ : Fold.Operator F₁}
variable {P₀ : Presentation V I} {Q₀ : Presentation V B.H.carrier}
  {R₀ : Presentation V F₁.H.carrier} {U₀ : Presentation V Y₁.H.carrier}

def Quiet (w : Bilinear G H D) := ∀ x y, Tor x → Tor y → w.val x y = 1

def Image (w : Bilinear G H D) (t : Bilinear T' W' D) :=
  ∃ (p : Arrow G T') (q : Arrow H W'), ∀ x y, t.val (p.val x) (q.val y) = w.val x y

def Solves (w : Bilinear G H D) (t : Bilinear T' W' D) :=
  ∃ (p : Arrow G T') (q : Arrow H W'),
    (∀ x y, Tor x → t.val (p.val x) (q.val y) = w.val x y) ∧ ∀ y, Tor y → q.val y=1

theorem correct {t : Bilinear T' W' D} (a : Abelian T') (v : Divisible T') (h : Reads t)
    (g : Abelian G) (b : Abelian H) (l : V.AtMost G.carrier (V.power V.omega))
    (m : V.AtMost H.carrier (V.power V.omega)) (w : Bilinear G H D) (e : Quiet w) :
    Solves w t := by
  obtain ⟨L,⟨r⟩⟩ := Cosets.restrict (tor g)
  obtain ⟨K,f,k,u,c⟩ := Rational.quotient b
  let id : Arrow H H := ⟨fun y => y,fun d => d,fun _ _ => rfl⟩
  let s := Rational.flip (Truncation.pull w r.toArrow id)
  obtain ⟨z,o⟩ := Rational.descend f s (fun y x n => e _ _ (r.mem x) n)
  have i : All L := by
    intro x
    obtain ⟨n,a,p⟩ := r.mem x
    exact ⟨_,a,r.inj (by rw [r.toArrow.pow,p,r.toArrow.one])⟩
  have j : Abelian L := by
    intro x y
    apply r.inj
    rw [r.times,r.times,g]
  obtain ⟨p,q,_,d⟩ := h L K j k i c (IU16410.ZFCModel.trans (sub_bound r.sub) l)
    (IU16410.ZFCModel.trans u m) (Rational.flip z)
  obtain ⟨x,j⟩ := through g a v r.toArrow p
    (fun _ z => (congrArg p.val (r.inj (z.trans r.toArrow.one.symm))).trans p.one)
  refine ⟨x,Summands.compose f.toArrow q,?_,?_⟩
  · intro i y t'
    let v := Point.read L i.v
    have z : r.val v = i := r.back t'
    rw [←z,j]
    exact (d v (f.val y)).trans (o y v)
  intro y k
  change q.val (f.val y) = _
  rw [(f.kernel y).mpr k,q.one]

def diff (d : Abelian D) (w z : Bilinear G H D) : Bilinear G H D where
  val x y := w.val x y * (z.val x y)⁻¹
  df x y := (w.df x y).mul (z.df x y).inv
  left := by
    let _ : CommGroup (Point D) := { (inferInstance : _root_.Group (Point D)) with mul_comm := d }
    intro x y a
    rw [w.left,z.left,mul_inv_rev]
    ac_rfl
  right := by
    let _ : CommGroup (Point D) := { (inferInstance : _root_.Group (Point D)) with mul_comm := d }
    intro x y a
    rw [w.right,z.right,mul_inv_rev]
    ac_rfl
end OneCircle
end Interval
end IU1636.Relative
