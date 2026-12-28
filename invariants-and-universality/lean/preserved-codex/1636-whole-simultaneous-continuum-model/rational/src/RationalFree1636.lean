import RationalSparse1636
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

theorem extend (g : Abelian G) (h : Abelian H) (v : Divisible H)
    {S : Point G → Point H → Prop} (d : Formula S)
    (e : ∀ x y, S x y → ∀ n, Span (fun t => t=1) (Off S x y) (power x n) → n=0) :
    ∃ p : Arrow G H, ∀ x y, S x y → p.val x = y := by
  let F (x : Point G) (y : Point H) := x=1 ∧ y=1
  have fd : Formula F := fun l k =>
    (IU16410.DP.eqG l (DG.const _ _)).both (IU16410.DP.eqG k (DG.const _ _))
  have a : Plane F := by
    refine ⟨⟨rfl,rfl⟩,?_,?_⟩
    · rintro _ _ _ _ ⟨rfl,rfl⟩ ⟨rfl,rfl⟩
      exact ⟨one_mul _,one_mul _⟩
    rintro _ _ ⟨rfl,rfl⟩
    exact ⟨inv_one,inv_one⟩
  have m : Meets F S := by
    apply meetings (trivial G).1 d (fun _ _ h => h.1)
    · intro x y b n t
      rw [e _ _ b _ t,start]
    intro x y b n t
    have w : n=0 := e _ _ b _ (Cyclic.seed (.inl t))
    rw [w,start,start]
    exact ⟨rfl,rfl⟩
  have j : Single (Closure F S) := Stitch.complete fd a (fun _ r => r.2) d
    (fun x y z w _ _ => ⟨commutatorElement_eq_one_iff_mul_comm.mpr (g x z),
      commutatorElement_eq_one_iff_mul_comm.mpr (h y w)⟩) m
  obtain ⟨f,l,u⟩ := extend_graph g h v (Closure.formula fd d) (Closure.plane _ _) j
  exact ⟨Arrow.ofMap l,fun x y b =>
    Point.ext ((ev_map l.1 x.mem).symm.trans (u _ _ (Closure.seed b)))⟩

theorem send (g : Abelian G) (h : Abelian H) (v : Divisible H)
    (b : Free (part G I)) {φ : Point G → Point H}
    (d : ∀ {𝒳 : Type} {𝒞 : V.Ctx 𝒳} {x : 𝒳 → Point G}, DG 𝒞 x → DG 𝒞 (fun t => φ (x t))) :
    ∃ p : Arrow G H, ∀ x, part G I x → p.val x = φ x := by
  let S (x : Point G) (y : Point H) := part G I x ∧ y = φ x
  have f : Formula S := fun x y => (Cyclic.partD _ _ x).both (IU16410.DP.eqG y (d x))
  have e : ∀ x y, S x y → ∀ n, Span (fun t => t=1) (Off S x y) (power x n) → n=0 := by
    rintro x y ⟨i,rfl⟩ n t
    apply b _ i n
    refine hull_le (hull_group (withoutD (Cyclic.partD G I) x)) ?_ _ t
    rintro z (rfl|⟨_,⟨l,rfl⟩,m⟩)
    · exact (hull_group (withoutD (Cyclic.partD G I) x)).one
    exact Cyclic.seed ⟨l,fun k => m ⟨k,congrArg φ k⟩⟩
  obtain ⟨p,j⟩ := extend g h v f e
  exact ⟨p,fun x i => j _ _ ⟨i,rfl⟩⟩
end Rational
end Interval
end IU1636.Relative
