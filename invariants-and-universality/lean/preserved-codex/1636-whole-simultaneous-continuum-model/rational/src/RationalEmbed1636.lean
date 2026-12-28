import RationalFree1636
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
namespace Rational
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

open Stitch
variable {L : Rational.Line V}
theorem recover (B : Sparse.Sum L.H I) (a : Abelian D) (v : Divisible D) (f : Arrow G D) :
    ∃ p : Arrow B.H D, ∀ x : Point G, part G I x → p.val (B.atom x.v L.mark) = f.val x := by
  let S (x : Point B.H) (y : Point D) := ∃ z : Point G, part G I z ∧
    x = B.atom z.v L.mark ∧ y = f.val z
  have d : Formula S := by
    intro _ _ _ _ x y
    apply IU16410.DP.exG
    exact (Cyclic.partD _ _ (DG.read (DF.here _))).both
      ((IU16410.DP.eqG x.up (B.atomD (DG.read (G:=G) (DF.here _)).val (DG.const _ _))).both
        (IU16410.DP.eqG y.up (f.df (DG.read (DF.here _)))))
  have e : ∀ x y, S x y → ∀ n, Span (fun t => t=1) (Off S x y) (power x n) → n=0 := by
    rintro _ _ ⟨z,j,rfl,rfl⟩ n t
    have k := kernel (proj B (i:=z.v) j)
    have m : B.get (power (B.atom z.v L.mark) n) z.v = 1 := by
      refine hull_le k ?_ _ t
      rintro _ (rfl|⟨_,⟨w,_,rfl,rfl⟩,o⟩)
      · exact k.one
      have u : z.v ≠ w.v := fun h => o (by rw [Point.ext h];exact ⟨rfl,rfl⟩)
      change B.get _ z.v = _
      rw [B.at_atom _ _ j,ite_eq_right u]
    rw [powers _ j,B.at_atom _ _ j,ite_eq_left rfl] at m
    exact Classical.byContradiction fun w => L.ne (L.clear _ ⟨n,N.pos w,m⟩)
  obtain ⟨p,j⟩ := extend B.abelian a v d e
  exact ⟨p,fun x i => j _ _ ⟨x,i,rfl,rfl⟩⟩

theorem represent (L : Rational.Line V) (g : Abelian G)
    (l : V.AtMost G.carrier (V.power V.omega)) :
    ∃ I, V.sub I G.carrier ∧ Free (part G I) ∧
      (∀ x : Point G, ∃ n : V.N, 0 < n ∧ Hull (part G I) (power x n)) ∧
      ∀ B : Sparse.Sum L.H I, ∃ p : Arrow G B.H, (∀ x, part G I x → p.val x = B.atom x.v L.mark) ∧
        ∀ x, p.val x = 1 ↔ Tor x := by
  obtain ⟨I,b,u,t⟩ := denominators g
  refine ⟨I,b,u,t,?_⟩
  intro B
  obtain ⟨p,m⟩ := send g B.abelian (div_sum B L.div) u (φ:=fun x => B.atom x.v L.mark)
    (fun a => B.atomD a.val (DG.const _ _))
  obtain ⟨D,_,a,v,_,h⟩ := Palette.divisible_output V
  obtain ⟨_,j,k⟩ := h G g l
  let f := Arrow.ofMap j
  obtain ⟨q,e⟩ := recover B a v f
  have y := equalizer (Summands.compose p q) f
  have z : Included (Hull (part G I)) (fun x => q.val (p.val x) = f.val x) :=
    hull_le y (fun x r => by rw [m x r,e x r])
  refine ⟨p,m,fun x => ⟨?_,fun w => clear_sum B L.clear _ (TorsionPairs.tor_map p w)⟩⟩
  intro w
  obtain ⟨n,i,r⟩ := t x
  have o := z _ r
  dsimp only at o
  rw [p.pow,w,Exponents.unit,q.one,←f.one] at o
  exact ⟨_,i,Point.ext (k _ _ (Point.mem _) (Point.mem _) (congrArg Point.v o.symm))⟩
end Rational
end Interval
end IU1636.Relative
