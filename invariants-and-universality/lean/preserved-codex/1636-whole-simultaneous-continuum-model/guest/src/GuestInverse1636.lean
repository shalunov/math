import NormalizedExtension1636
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
namespace Guest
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
open Resolution (Choice)
variable {R : Resolution.Cover V} {x₁ y₁ z₁ : Point R.F} {x₂ y₂ z₂ : Point R.K}
variable {Y' : Dual R.K G} {w : Bilinear G G D}
variable {c : Choice R G} {P₄ : Presentation V Y'.H.carrier}
  {P₅ : Presentation V R.F.carrier} {P₆ : Presentation V R.K.carrier}
open Normalized (Extension along along_at)
variable {E' : Extension R Y' w p'}
variable {B : Sparse.Sum R.F I} {N : Sparse.Sum R.K I} {U : Sparse.Sum R.L.H I}
variable {f : Arrow G H} {q : Cosets.Quot (f.image (whole G)) T'}

theorem total {S : Point G → Point H → Prop} (d : Formula S) (h : Plane S) (s : Single S)
    (a : ∀ x, Defined S x) : ∃ p : Arrow G H, ∀ x y, S x y → p.val x = y := by
  obtain ⟨f,m,t⟩ := Plane.total d h s a
  let p := Arrow.ofMap m
  refine ⟨p,fun x y e => h.equal s ?_ e⟩
  have u := t x
  rw [ev_map m.1 x.mem] at u
  change S x (Point.read H (p.val x).v) at u
  rwa [Point.read_v] at u

theorem into (q : Cosets.Quot (f.image (whole G)) T') (i : Function.Injective f.val)
    (p : Arrow W' H) (k : ∀ x, q.val (p.val x) = 1) :
    ∃ r : Arrow W' G, ∀ x, f.val (r.val x) = p.val x := by
  let S (x : Point W') (y : Point G) := f.val y = p.val x
  have d : Formula S := fun x y => IU16410.DP.eqG (f.df y) (p.df x)
  have h : Plane S := by
    unfold S
    refine ⟨f.one.trans p.one.symm,?_,?_⟩
    · intro x y z w a b
      rw [f.times,p.times,a,b]
    intro x y a
    rw [f.inverse,p.inverse,a]
  have l (x) : Defined S x := by
    obtain ⟨y,_,b⟩ := (q.kernel _).mp (k x)
    exact ⟨y,b⟩
  obtain ⟨r,t⟩ := total d h (fun _ u => i (u.trans (p.one.trans f.one.symm))) l
  refine ⟨r,fun x => ?_⟩
  obtain ⟨y,b⟩ := l x
  rw [t _ _ b]
  exact b
end Guest
end Interval
end IU1636.Relative
