import NormalizedGlue1636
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
namespace Normalized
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
variable {q' : Cosets.Quot K' H} {f' : Arrow G H}
variable {N' : Sparse.Sum H I} {QI : Presentation V I}
  {PB : Presentation V B'.H.carrier} {PN : Presentation V N'.H.carrier}
variable {f : Point G → Point H}
variable {B : Sparse.Sum R.F I} {N : Sparse.Sum R.K I}
  {PB' : Presentation V B.H.carrier} {PN' : Presentation V N.H.carrier}
variable {B₂' : Sparse.Sum R.F Y'.H.carrier} {N₂' : Sparse.Sum R.K Y'.H.carrier}
  {PB₂ : Presentation V B₂'.H.carrier} {PN₂ : Presentation V N₂'.H.carrier}
variable {A' : Twist (null G H)} {PA : Presentation V A'.H.carrier}
variable {T : Twist (null G B₂'.H)} {PT : Presentation V T.H.carrier}
variable {t : Bilinear B₂'.H B₂'.H D} {u : Bilinear G B₂'.H D} {e : Arrow N₂'.H G}

structure Product (V : ZFCModel.{0}) (G H : GroupCode V)
    (P : Presentation V G.carrier) (Q : Presentation V H.carrier)
    (T : Twist (null G H)) (U : Presentation V T.H.carrier) : Prop where
  law : Law U
  fst : Regular U P (row T).val
  snd : Regular U Q (col T).val
  merge : ∀ {Z A} {x : V.obj → Point G} {y : V.obj → Point H},
    Family V Z A → Sample P Z A x → Sample Q Z A y → Sample U Z A (fun t => T.pair (x t) (y t))

theorem product (T : Twist (null G H)) (l : Law P₁) (k : Law P₂) :
    ∃ P : Presentation V T.H.carrier, Product V G H P₁ P₂ T P := by
  obtain ⟨P,g,a⟩ := Heisenberg.chart T l k (null_borel _ _)
  exact ⟨P,g,fun r x => Law.read (Charts.fst _ _ r (a.mp x)),
    fun r x => Law.read (Charts.snd _ _ r (a.mp x)),
    fun r x y => a.mpr (Charts.ordered _ _ r x y)⟩

def negMap (g : Abelian G) (e : Arrow H G) : Arrow H G where
  val x := (e.val x)⁻¹
  df h := (e.df h).inv
  times x y := by rw [e.times,mul_inv_rev,g]

def graph (T : Twist (null G B.H)) (g : Abelian G) (e : Arrow N.H G) :=
  both T (negMap g e) (inc B N)

theorem split (T : Twist (null G B.H)) {P : Presentation V T.H.carrier}
    (g : Abelian G) (l : Law P₁) (e : Arrow N.H G)
    (b : Layout QI P₅ R.F.id PB') (n : Layout QI P₆ R.K.id PN')
    (a : Product V G B.H P₁ PB' T P) (r : Regular PN' P₁ e.val) :
    Nonempty (Split (graph (B:=B) (N:=N) T g e) P) := by
  refine ⟨⟨fun x => cut B N ((col T).val x),fun t => cutD _ _ ((col T).df t),?_,?_⟩⟩
  · intro x y
    simp only [graph,both,Arrow.times,col_eq,cut_slide]
  intro Z A x v h
  have k := cut_plot (B:=B) (N:=N) b n v (a.snd v h)
  exact a.merge v (l.inv v (r v k)) (inc_plot (B:=B) (N:=N) b n v k)

def first (T : Twist (null G H)) : Arrow G T.H where
  val x := T.pair x 1
  df d := T.pairD d (DG.const _ _)
  times x y := by rw [T.product]; simp only [null,mul_one]

def last (T : Twist (null G H)) : Arrow H T.H where
  val y := T.pair 1 y
  df d := T.pairD (DG.const _ _) d
  times x y := by rw [T.product]; simp only [null,mul_one]

theorem graph_eq (T : Twist (null G B.H)) (g : Abelian G) (e : Arrow N.H G)
    (q : Cosets.Quot ((graph (B:=B) (N:=N) T g e).image (whole N.H)) H) (x : Point N.H) :
    q.val (T.pair 1 ((inc B N).val x)) = q.val (T.pair (e.val x) 1) := by
  apply (q.eq_iff _ _).mpr
  refine ⟨x,True.intro,?_⟩
  rw [T.negative,T.product]
  simp only [graph,both,negMap,null,inv_one,mul_one,one_mul]
end Normalized
end Interval
end IU1636.Relative
