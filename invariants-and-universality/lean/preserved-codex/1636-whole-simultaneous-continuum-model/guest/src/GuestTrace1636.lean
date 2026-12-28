import GuestLift1636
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

variable (B : Sparse.Sum R.F I) (N : Sparse.Sum R.K I) (U : Sparse.Sum R.L.H I)

theorem trace (E : Extension R Y' w p') (p : Arrow N.H G) :
    ∃ z : Arrow B.H E.H, ∀ x,
      z.val ((Normalized.inc B N).val x) = E.embed.val (p.val x) := by
  let P (i : V.obj) (y : Point Y'.H) := ∀ k, Y'.eval.val y k = p.val (N.atom i k)
  obtain ⟨v,m,j⟩ := family I (P:=P) (by
    intro _ _ _ _ i y
    apply IU16410.DP.allG
    exact IU16410.DP.eqG (Y'.eval.df y.up (DG.read (DF.here _)))
      (p.df (N.atomD i.up (DG.read (DF.here _)))))
    (fun i _ => Y'.chars (Summands.compose (N.axis i) p))
  obtain ⟨r,b⟩ := Palette.free B E.swap
    (φ:=fun i x => E.letter (V.ev v i) x)
    (fun i x => E.df ((DF.const _ _).ev i) x) (fun _ h => E.linear _ (ev_mem m h))
  refine ⟨r,Fold.unique (B':=N) (q:=Summands.compose (Normalized.inc B N) r)
    (r:=Summands.compose p E.embed) ?_⟩
  intro i h k
  let y : Point Y'.H := ⟨_,ev_mem m h⟩
  have d : Y'.eval.val y k = p.val (N.atom i k) := by
    have t := j i h k
    change Y'.eval.val (Point.read Y'.H y.v) k = _ at t
    rwa [Point.read_v] at t
  change r.val ((along N B R.r.toArrow).val _) = E.embed.val (p.val _)
  rw [along_at,b i h,←d]
  exact E.agree y k

theorem onto (x : Point U.H) : ∃ y, (along B U R.q.toArrow).val y = x := by
  let f (y : Point R.L.H) := R.q.sectionAt y * (R.q.sectionAt 1)⁻¹
  have d : Normalized.Internal f := fun h => (R.q.lift_df h).mul (DG.const _ _)
  have n : f 1 = 1 := mul_inv_cancel _
  refine ⟨route U B (fun _ => f) x,?_⟩
  apply U.ext
  intro i h
  change U.get (route B U (fun _ => R.q.val) _) i = _
  rw [Normalized.coord _ _ R.q.df R.q.toArrow.one _ h,Normalized.coord _ _ d n _ h]
  unfold f
  rw [R.q.times,R.q.toArrow.inverse,R.q.back,R.q.back,inv_one,mul_one]

theorem vanishes (x : Point N.H) :
    (along B U R.q.toArrow).val ((Normalized.inc B N).val x) = 1 := by
  apply U.ext
  intro i h
  change U.get (route B U (fun _ => R.q.val) (route N B (fun _ => R.r.val) x)) i = _
  rw [Normalized.coord _ _ R.q.df R.q.toArrow.one _ h,
    Normalized.coord _ _ R.r.df R.r.toArrow.one _ h,R.back,U.one h]

theorem image (x : Point B.H) (a : (along B U R.q.toArrow).val x = 1) :
    (Normalized.inc B N).val (Normalized.cut B N x) = x := by
  apply B.ext
  intro i h
  have b := congrArg (fun y => U.get y i) a
  change U.get (route B U (fun _ => R.q.val) x) i = _ at b
  rw [Normalized.coord _ _ R.q.df R.q.toArrow.one _ h,U.one h] at b
  change B.get (route N B (fun _ => R.r.val) (route B N (fun _ => Normalized.rem R) x)) i = _
  rw [Normalized.coord _ _ R.r.df R.r.toArrow.one _ h,
    Normalized.coord _ _ (Normalized.remD R) (Normalized.unit R) _ h]
  let k := Point.read R.K (B.get x i).v
  have j : R.r.val k = B.get x i := R.r.back ((R.q.kernel _).mp b)
  have u := Normalized.slide R 1 k
  rw [one_mul,Normalized.unit,one_mul,j] at u
  rwa [u]
end Guest
end Interval
end IU1636.Relative
