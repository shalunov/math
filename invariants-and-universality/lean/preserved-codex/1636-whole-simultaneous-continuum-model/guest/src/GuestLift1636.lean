import GuestInverse1636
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

theorem family {P : V.obj → Point G → Prop} (I : V.obj)
    (d : ∀ {𝒳 : Type} {𝒞 : V.Ctx 𝒳} {i : 𝒳 → V.obj} {x : 𝒳 → Point G},
      DF 𝒞 i → DG 𝒞 x → DP 𝒞 (fun z => P (i z) (x z)))
    (h : ∀ i, V.mem i I → ∃ x, P i x) :
    ∃ f, V.Map f I G.carrier ∧ ∀ i, V.mem i I → P i (Point.read G (V.ev f i)) := by
  obtain ⟨_,b⟩ := V.defineRel I G.carrier (fun i x => P i (Point.read G x))
    (d DF.here1 (DG.read (DF.here _)))
  obtain ⟨f,m,e⟩ := select b (fun i a => by
    obtain ⟨x,k⟩ := h i a
    exact ⟨_,x.mem,by rw [Point.read_v];exact k⟩)
  exact ⟨f,m,fun i a => by rw [ev_map m a];exact e i a⟩

theorem raise (R : Resolution.Cover V) (B : Sparse.Sum R.F I) (U : Sparse.Sum R.L.H I)
    (a : Abelian H) {K : Point H → Prop} (q : Cosets.Quot K T') (l : Arrow U.H T') :
    ∃ r : Arrow B.H H, ∀ x, q.val (r.val x) = l.val ((along B U R.q.toArrow).val x) := by
  obtain ⟨C⟩ := Rational.dual R.F a
  let P (i : V.obj) (y : Point C.H) := ∀ x,
    q.val (C.eval.val y x) = l.val (U.atom i (R.q.val x))
  have e (i) (_ : V.mem i I) : ∃ y, P i y := by
    obtain ⟨p,h⟩ := R.lift a q (Summands.compose R.q.toArrow (Summands.compose (U.axis i) l))
    obtain ⟨y,b⟩ := C.chars p
    exact ⟨y,fun x => (congrArg q.val (b x)).trans (h x)⟩
  obtain ⟨v,_,j⟩ := family I (P:=P) (by
    intro _ _ _ _ i y
    apply IU16410.DP.allG
    exact IU16410.DP.eqG (q.df (C.eval.df y.up (DG.read (DF.here _))))
      (l.df (U.atomD i.up (R.q.df (DG.read (DF.here _)))))) e
  obtain ⟨r,b⟩ := Palette.free B a
    (φ:=fun i x => C.eval.val (Point.read C.H (V.ev v i)) x)
    (fun i x => C.eval.df (DG.read ((DF.const _ _).ev i)) x) (fun _ _ => C.eval.right _)
  refine ⟨r,Fold.unique (B':=B) (q:=Summands.compose r q.toArrow)
    (r:=Summands.compose (along B U R.q.toArrow) l) ?_⟩
  intro i h x
  change q.val (r.val _) = l.val ((along B U R.q.toArrow).val _)
  rw [b i h,along_at]
  exact j i h x
end Guest
end Interval
end IU1636.Relative
