import ResolutionCover1636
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
namespace Resolution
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
open BorelFunctions (idArrow)
variable {R₁ : Rational.Line V}
variable {R : Cover V} {x₁ y₁ z₁ : Point R.F} {x₂ y₂ z₂ : Point R.K}

namespace Cover
variable (R : Cover V)
def At (n : V.N) (x : Point R.F) (y : Point R.K) :=
  ∃ z, x = R.r.val y * power z n

theorem atD {i : 𝒳 → V.N} {x : 𝒳 → Point R.F} {y : 𝒳 → Point R.K}
    (a : DN 𝒞 i) (b : DG 𝒞 x) (c : DG 𝒞 y) :
    DP 𝒞 (fun t => R.At (i t) (x t) (y t)) := by
  apply IU16410.DP.exG
  exact IU16410.DP.eqG b.up ((R.r.df c.up).mul (internal_power (DG.read (DF.here _)) a.up))

theorem available (h : 0 < n') (x : Point R.F) : ∃ k, R.At n' x k := by
  obtain ⟨w,e⟩ := R.L.div _ h (R.q.val x)
  let y := R.q.sectionAt w
  have l : R.q.val (power y n') = R.q.val x := by
    rw [R.q.toArrow.pow]
    exact (congrArg (fun z => power z n') (R.q.back w)).trans e
  have a := (R.q.eq_iff _ _).mp l.symm
  exact ⟨Point.read R.K (x*(power y n')⁻¹).v,y,by rw [R.r.back a,inv_mul_cancel_right]⟩

variable {R : Cover V} {x₁ y₁ : Point R.F} {x₂ y₂ : Point R.K}
theorem At.prod (a : R.At n' x₁ x₂) (b : R.At n' y₁ y₂) : R.At n' (x₁*y₁) (x₂*y₂) := by
  obtain ⟨z,rfl⟩ := a
  obtain ⟨w,rfl⟩ := b
  let _ : CommGroup (Point R.F) := { (inferInstance : _root_.Group (Point R.F)) with mul_comm := R.swap }
  refine ⟨z*w,?_⟩
  rw [R.r.times,Exponents.prod (R.swap _ _)]
  ac_rfl

theorem At.inv (a : R.At n' x₁ x₂) : R.At n' x₁⁻¹ x₂⁻¹ := by
  obtain ⟨z,rfl⟩ := a
  exact ⟨z⁻¹,by rw [R.r.toArrow.inverse,Exponents.inv,mul_inv_rev,R.swap]⟩

theorem At.lower (a : R.At (n'*j') x₁ x₂) : R.At n' x₁ x₂ := by
  obtain ⟨z,rfl⟩ := a
  exact ⟨power z j',by rw [mul_comm n' j',Exponents.mul]⟩

theorem At.compare (a : R.At n' x₁ x₂) (b : R.At n' x₁ y₂) (e : 0 < n') :
    ∃ k : Point R.K, x₂ * y₂⁻¹ = power k n' := by
  obtain ⟨z,h⟩ := a.prod b.inv
  rw [mul_inv_cancel] at h
  have m : R.q.val (power z n') = 1 := by
    have l := congrArg R.q.val h
    rw [R.q.times,R.back,one_mul,R.q.toArrow.one] at l
    exact l.symm
  rw [R.q.toArrow.pow] at m
  have r := (R.q.kernel _).mp (R.L.clear _ ⟨_,e,m⟩)
  refine ⟨(Point.read R.K z.v)⁻¹,R.r.inj ?_⟩
  rw [R.r.toArrow.pow,R.r.toArrow.inverse,R.r.back r,Exponents.inv]
  exact eq_inv_of_mul_eq_one_left h.symm

theorem At.refl (R : Cover V) (x : Point R.K) (n : V.N) : R.At n (R.r.val x) x :=
  ⟨1,by rw [Exponents.unit,mul_one]⟩
end Cover
end Resolution
end Interval
end IU1636.Relative
