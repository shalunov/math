import NormalizedRemainder1636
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

theorem evaluation (g : Abelian G) (l : Law P₁) (e : Y'.eval.Borel P₄ P₆ P₁)
    (n : Layout P₄ P₆ R.K.id PN₂) :
    ∃ t : Arrow N₂'.H G, Regular PN₂ P₁ t.val ∧
      ∀ y : Point Y'.H, ∀ k, t.val (N₂'.atom y.v k) = Y'.eval.val y k := by
  obtain ⟨C⟩ := direct_sum g Y'.H.carrier
  obtain ⟨o⟩ := operator C g
  obtain ⟨_,s⟩ := layout P₄ P₁ G.unit_mem C.carrier
  let φ i k := Y'.eval.val (Point.read Y'.H i) k
  have d : Coefficients φ := fun i x => Y'.eval.df (DG.read i) x
  have p : Preserves Y'.H.carrier φ := fun _ _ => Y'.eval.right _
  refine ⟨Fold.lift N₂' o d p,?_,?_⟩
  · intro Z A x a b
    exact evaluate o (Φ:=fun _ => φ) a n s l b (fun _ i k => d i k) (fun _ _ => p)
      (fun i k => e a (Law.read i) k)
  intro y k
  simp only [Fold.lift,Fold.atom _ _ d p y.mem,φ,Point.read_v]

theorem mixed (c : Choice R G) (g : Abelian G) (l : Law P₁) (e : Y'.eval.Borel P₄ P₆ P₁)
    (b : w.Borel P₁ P₁ p') (d : Abelian D) (k : Law p') (n : Layout P₄ P₅ R.F.id PB₂) :
    ∃ t : Bilinear G B₂'.H D, t.Borel P₁ PB₂ p' ∧ ∀ s, ∀ y : Point Y'.H, ∀ x,
      t.val s (B₂'.atom y.v x) = c.val Y' w y s x := by
  obtain ⟨C⟩ := direct_sum d Y'.H.carrier
  obtain ⟨o⟩ := operator C d
  obtain ⟨_,r⟩ := layout P₄ p' D.unit_mem C.carrier
  let m : Matrix G.carrier Y'.H.carrier G R.F D :=
    ⟨fun _ j => c.val Y' w (Point.read Y'.H j),fun _ j s x => c.df_val _ _ (DG.read j) s x,
      fun _ _ _ _ => (c.mixed Y' w g _).left,fun _ _ _ _ => (c.mixed Y' w g _).right⟩
  let t : Bilinear G B₂'.H D :=
    ⟨m.line B₂' o G.id,fun s x => m.lineD _ _ (DF.const _ _) s x,
      m.line_left _ _ G.unit_mem,m.line_right _ _ G.unit_mem⟩
  refine ⟨t,?_,?_⟩
  · intro Z A s x a h i
    exact evaluate o (Φ:=fun z => m.along G.id (s z)) a n r k i
      (fun z j y => m.df (DF.const _ _) j (h.dg z) y) (fun _ _ => m.linear G.unit_mem _)
      (fun j y => c.plot l e b a h (Law.read j) y)
  intro s y x
  exact (Fold.atom B₂' o (m.alongD G.id s) (m.linear G.unit_mem s) y.mem x).trans
    (by simp only [Matrix.along,m,Point.read_v])
end Normalized
end Interval
end IU1636.Relative
