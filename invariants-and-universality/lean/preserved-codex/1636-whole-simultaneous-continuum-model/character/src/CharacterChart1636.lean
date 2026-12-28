import CharacterCurry1636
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
namespace Character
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
variable {M : Dual T' D} {N : Dual H D} {B : Sparse.Sum C.G (Tag V)} {Y' : Dual C.G B.H}
variable {PB : Presentation V B.H.carrier} {PY : Presentation V Y'.H.carrier}

def Evaluated (L : Dual G H) (P : Presentation V L.H.carrier) (Q : Presentation V H.carrier) :=
  ∀ {Z A} {u : V.obj → Point L.H}, Family V Z A → InternalFn V (fun z => (u z).v) →
    (∀ x, Sample Q Z A (fun z => L.eval.val (u z) x)) → Sample P Z A u

theorem presentation (L : Dual G H) (s : V.AtMost G.carrier V.omega)
    (P₁ : Presentation V G.carrier) (l : Law P₂) :
    ∃ Q : Presentation V L.H.carrier, Law Q ∧ L.eval.Borel Q P₁ P₂ ∧ Evaluated L Q P₂ := by
  obtain ⟨Q,u,e⟩ := TorsionPairs.induced (Palette.array_law L.E s l)
    (OneCircle.measurable L s l) L.r
  refine ⟨Q,u,?_,?_⟩
  · intro Z A x y a m n
    have t := e.mp m
    have r := Palette.switch (δ:=fun i z => V.ev (L.r.val (x z)).v i) a s n
      (fun i z => (t.1 z).ev i) (fun _ b => P₂.project _ _ a t b)
    exact Law.read r
  intro Z A x a m n
  apply e.mpr
  refine P₂.assemble s L.E.carrier (fun t => (L.r.df (m t)).val)
    (fun _ _ => L.E.map _) ?_
  intro i b
  let y : Point G := ⟨_,b⟩
  refine plot_congr _ (n y) (fun t => (L.r.df (m t)).val.ev (DF.const _ _)) ?_
  intro z _
  exact point_v (L.E.map (L.r.val (x z))) b

theorem square (L : Dual G H) {Q : Presentation V L.H.carrier}
    (e : L.eval.Borel Q P₁ P₂) (a : Evaluated L Q P₂)
    {w : Bilinear H L.H H} (b : w.Borel P₂ Q P₂) :
    ∃ t : Bilinear L.H L.H L.H, t.Borel Q Q Q ∧
      ∀ x y z, L.eval.val (t.val x y) z = w.val (L.eval.val x z) y := by
  obtain ⟨t,h⟩ := curry L (nested L w)
  refine ⟨t,?_,h⟩
  intro Z A x y r m n
  apply a r (fun i => (t.df (m.dg i) (n.dg i)).val)
  intro z
  simp only [h,nested]
  exact b r (e r m (show Sample P₁ _ _ (fun _ => z) from P₁.const r z.mem)) n
end Character
end Interval
end IU1636.Relative
