import BasicLift1636
import SkewRelative1636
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
namespace Basic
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
open TorsionPairs (Tor All tor)
variable {x y z : Point G} {i j n m : V.N}
variable {K : Point G → Prop}
open Residue (multiples)
open Rational (Clear)
open Summands (Compatible)
variable {q : Cosets.Quot (multiples G n) H} {F : Point H → Point D → Prop}
open Heisenberg (Exponent)
variable {R : Point G → Point H → Prop}

structure Foundation (G : GroupCode V) where
  I : V.obj
  sub : V.sub I G.carrier
  independent : Independent (part G I)
  pure : Pure (whole G) (Hull (part G I))
  inside : Included (Hull (part G I)) Tor
  dense : ∀ n : V.N, 0 < n → ∀ x, Tor x → Layer (Hull (part G I)) n x

theorem hull_iff {K : Point H → Prop} (s : Restriction K G)
    (a : V.sub I G.carrier) (x : Point G) :
    Hull (part H I) (s.val x) ↔ Hull (part G I) x := by
  constructor
  · have d := s.toArrow.subgroup (hull_group (partD G I))
    intro e
    have k : Included (part H I) (s.toArrow.image (Hull (part G I))) := by
      intro y i
      let z : Point G := ⟨_,a _ i⟩
      exact ⟨z,seed i,Point.ext (s.inc z)⟩
    obtain ⟨z,l,w⟩ := hull_le d k _ e
    exact s.inj w ▸ l
  have d := Cosets.Arrow.pull s.toArrow (hull_group (partD H I))
  exact hull_le d (fun z i => seed (show V.mem (s.val z).v I by rw [s.inc];exact i)) x

theorem foundation (g : Abelian G) : Nonempty (Foundation G) := by
  obtain ⟨T,⟨r⟩⟩ := Cosets.restrict (tor g)
  obtain ⟨t,o⟩ := Guest.torsion r g
  obtain ⟨S⟩ := basic t o
  have d := tor g
  have i : Included (Hull (part G S.I)) Tor :=
    hull_le d (fun x h => (r.image x).mp (S.sub _ h))
  have f := hull_iff r S.sub
  refine ⟨⟨S.I,fun _ h => r.sub _ (S.sub _ h),?_,?_,i,?_⟩⟩
  · intro x b n e
    let y : Point T := ⟨_,S.sub _ b⟩
    have m : r.val y = x := Point.ext (r.inc y)
    have l := r.toArrow.subgroup (hull_group (withoutD (partD T S.I) y))
    have z : Included (Without (part G S.I) x)
        (r.toArrow.image (Hull (Without (part T S.I) y))) := by
      rintro p ⟨u,v⟩
      let w : Point T := ⟨_,S.sub _ u⟩
      have s : r.val w = p := Point.ext (r.inc w)
      exact ⟨w,seed ⟨u,fun a => v (s.symm.trans ((congrArg r.val a).trans m))⟩,s⟩
    obtain ⟨q,j,c⟩ := hull_le l z _ e
    rw [←m,←r.toArrow.pow] at c
    have k := S.independent y b n (r.inj c ▸ j)
    rw [←m,←r.toArrow.pow,k,r.toArrow.one]
  · intro x n _ h
    by_cases a : n=0
    · exact ⟨1,(hull_group (partD _ _)).one,by rw [a,start,start]⟩
    have m := divisibility (N.pos a) (i _ h)
    let y := Point.read T x.v
    have e : r.val y = x := r.back m
    obtain ⟨z,b,k⟩ := S.pure y n True.intro ((f _).mp (by rw [r.toArrow.pow,e];exact h))
    exact ⟨_,(f _).mpr b,by rw [←r.toArrow.pow,k,r.toArrow.pow,e]⟩
  intro n p x h
  obtain ⟨y,k⟩ := S.dense n p (Point.read T x.v)
  have u := (f _).mpr k
  rw [r.times,r.toArrow.inverse,r.toArrow.pow,r.back h] at u
  exact ⟨_,u⟩
end Basic
end Interval
end IU1636.Relative
