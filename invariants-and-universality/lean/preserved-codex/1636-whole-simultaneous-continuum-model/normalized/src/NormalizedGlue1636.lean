import NormalizedSum1636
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

def Glued (w : Bilinear G G D) (Y : Dual R.K G) {B : Sparse.Sum R.F Y.H.carrier}
    {N : Sparse.Sum R.K Y.H.carrier} (e : Arrow N.H G)
    (u : Bilinear G B.H D) (t : Bilinear B.H B.H D) :=
  (∀ s x, u.val s ((inc B N).val x) = w.val s (e.val x)) ∧
  ∀ x y, t.val ((inc B N).val x) y = u.val (e.val x) y

theorem glued (c : Choice R G)
    (a : ∀ i : Point Y'.H, ∀ k, e.val (N₂'.atom i.v k) = Y'.eval.val i k)
    (b : ∀ s, ∀ i : Point Y'.H, ∀ x, u.val s (B₂'.atom i.v x) = c.val Y' w i s x)
    (h : ∀ i j : Point Y'.H, ∀ k x,
      t.val (B₂'.atom i.v (R.r.val k)) (B₂'.atom j.v x) = c.val Y' w j (Y'.eval.val i k) x) :
    Glued w Y' (B:=B₂') (N:=N₂') e u t := by
  constructor
  · intro s x
    refine Fold.unique (B':=N₂') (q:=Summands.compose (inc B₂' N₂') (Residue.right u s))
      (r:=Summands.compose e (Residue.right w s)) ?_ x
    intro i p k
    let z : Point Y'.H := ⟨i,p⟩
    change u.val s ((along N₂' B₂' R.r.toArrow).val (N₂'.atom z.v k)) =
      w.val s (e.val (N₂'.atom z.v k))
    rw [along_at,b,c.back,a]
  intro x y
  refine Fold.unique (B':=N₂') (q:=Summands.compose (inc B₂' N₂') (Residue.left t y))
    (r:=Summands.compose e (Residue.left u y)) ?_ x
  intro i p k
  let z : Point Y'.H := ⟨i,p⟩
  change t.val ((along N₂' B₂' R.r.toArrow).val (N₂'.atom z.v k)) y =
    u.val (e.val (N₂'.atom z.v k)) y
  rw [along_at,a]
  refine Fold.unique (B':=B₂') (q:=Residue.right t _) (r:=Residue.right u _) ?_ y
  intro j q l
  let m : Point Y'.H := ⟨j,q⟩
  exact (h z m k l).trans (b _ m l).symm

theorem blocks (c : Choice R G) (g : Abelian G) (l : Law P₁) (f : Y'.eval.Borel P₄ P₆ P₁)
    (b : w.Borel P₁ P₁ p') (d : Abelian D) (k : Law p') (v : BorelFunctions.Roots p')
    (n : Layout P₄ P₅ R.F.id PB₂)
    (a : ∀ i : Point Y'.H, ∀ k, e.val (N₂'.atom i.v k) = Y'.eval.val i k) :
    ∃ (u z : Bilinear G B₂'.H D) (t : Bilinear B₂'.H B₂'.H D),
      u.Borel P₁ PB₂ p' ∧ z.Borel P₁ PB₂ p' ∧ t.Borel PB₂ PB₂ p' ∧
        Glued w Y' (B:=B₂') (N:=N₂') e u t ∧
        Glued (Rational.flip w) Y' (B:=B₂') (N:=N₂') e z (Rational.flip t) := by
  obtain ⟨m,mb,mh⟩ := Resolution.matrix c g l f b d k v P₅
  obtain ⟨t,tb,th⟩ := m.interpolate B₂' B₂' n n d k mb
  obtain ⟨u,ub,uh⟩ := mixed c g l f b d k n
  obtain ⟨z,zb,zh⟩ := mixed (w:=Rational.flip w) c g l f (fun r x y => b r y x) d k n
  refine ⟨u,z,t,ub,zb,tb,glued c a uh ?_,glued c a zh ?_⟩
  · intro i j k x
    exact (th _ i.mem _ j.mem _ _).trans ((mh i j).1 k x)
  intro i j k x
  exact (th _ j.mem _ i.mem _ _).trans ((mh j i).2 x k)
end Normalized
end Interval
end IU1636.Relative
