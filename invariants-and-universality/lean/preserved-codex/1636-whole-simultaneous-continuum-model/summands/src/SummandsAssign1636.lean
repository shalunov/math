import SummandsChoice1636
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
namespace Summands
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
variable {x' y' : Point G} {z' : Point H} {A' : Alphabet V} {i' k' : V.N}

open Stitch
theorem assign (a : Abelian G) (b : Abelian H) (u : Basis (whole G) I)
    {φ : Point G → Point H}
    (d : ∀ {𝒳 : Type} {𝒞 : V.Ctx 𝒳} {x : 𝒳 → Point G}, DG 𝒞 x → DG 𝒞 (fun t => φ (x t)))
    (c : ∀ x, part G I x → Summands.Compatible x (φ x)) :
    ∃ q : Arrow G H, ∀ x, part G I x → q.val x = φ x := by
  let F (x : Point G) (y : Point H) := x = 1 ∧ y = 1
  let S (x : Point G) (y : Point H) := part G I x ∧ y = φ x
  have fd : Formula F := fun l k =>
    (IU16410.DP.eqG l (DG.const _ _)).both (IU16410.DP.eqG k (DG.const _ _))
  have sd : Formula S := fun l k => (partD G I l).both (IU16410.DP.eqG k (d l))
  have p : Plane F := by
    refine ⟨⟨rfl,rfl⟩,?_,?_⟩
    · rintro _ _ _ _ ⟨rfl,rfl⟩ ⟨rfl,rfl⟩
      exact ⟨one_mul _,one_mul _⟩
    rintro _ _ ⟨rfl,rfl⟩
    exact ⟨inv_one,inv_one⟩
  have m : Meets F S := by
    apply meetings (trivial G).1 sd (fun _ _ h => h.1)
    · rintro x _ ⟨i,rfl⟩ j h
      refine u.2.2.1 _ i j (hull_le (hull_group (withoutD (partD G I) x)) ?_ _ h)
      rintro z (rfl|⟨_,⟨l,rfl⟩,n⟩)
      · exact (hull_group (withoutD (partD G I) x)).one
      exact Cyclic.seed ⟨l,fun e => n ⟨e,congrArg φ e⟩⟩
    rintro x _ ⟨i,rfl⟩ j h
    exact ⟨h,c x i j h⟩
  have j : Single (Closure F S) := Stitch.complete fd p (fun _ r => r.2) sd
    (fun x y z w _ _ => ⟨commutatorElement_eq_one_iff_mul_comm.mpr (a x z),
      commutatorElement_eq_one_iff_mul_comm.mpr (b y w)⟩) m
  have l : Formula (Closure F S) := Closure.formula fd sd
  have g := Closure.plane F S
  have t : ∀ x, Defined (Closure F S) x := fun x => hull_le (domain l g)
    (fun z i => ⟨φ z,Closure.seed ⟨i,rfl⟩⟩) x (u.2.2.2 _ True.intro)
  obtain ⟨f,k,w⟩ := g.total l j t
  refine ⟨Arrow.ofMap k,fun x h => ?_⟩
  have y := w x
  rw [ev_map k.1 x.mem] at y
  change Closure F S x (Point.read H ((Arrow.ofMap k).val x).v) at y
  rw [Point.read_v] at y
  exact g.equal j y (Closure.seed ⟨h,rfl⟩)

end Summands
end Interval
end IU1636.Relative
