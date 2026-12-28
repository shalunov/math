import EnvelopeSection1636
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
namespace Envelope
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
open Basic Summands
open Heisenberg (Twist null row col both row_eq col_eq)
variable {Z' : Resolution.Integers V} {A' : Alphabet V} {B' : Sparse.Sum H I}

structure Partial (r : Section G H) (U : Foundation G) where
  rel : Point G → Point H → Prop
  formula : Formula rel
  plane : Plane rel
  single : Single rel
  defined : ∀ x, Hull (part G U.I) x → Defined rel x
  sub : ∀ x y, rel x y → Hull (part G U.I) x ∧ r.out.val y = x

open Stitch
theorem partial_section (a : Abelian G) (b : Abelian H) (r : Section G H) (U : Foundation G) :
    Nonempty (Partial r U) := by
  let I := U.I
  let φ := r.put
  let F (x : Point G) (y : Point H) := x = 1 ∧ y = 1
  let S (x : Point G) (y : Point H) := part G I x ∧ y = φ x
  have fd : Formula F := fun l k =>
    (IU16410.DP.eqG l (DG.const _ _)).both (IU16410.DP.eqG k (DG.const _ _))
  have sd : Formula S := fun l k => (partD G I l).both (IU16410.DP.eqG k (r.df l))
  have p : Plane F := by
    refine ⟨⟨rfl,rfl⟩,?_,?_⟩
    · rintro _ _ _ _ ⟨rfl,rfl⟩ ⟨rfl,rfl⟩
      exact ⟨one_mul _,one_mul _⟩
    rintro _ _ ⟨rfl,rfl⟩
    exact ⟨inv_one,inv_one⟩
  have m : Meets F S := by
    apply meetings (trivial G).1 sd (fun _ _ h => h.1)
    · rintro x _ ⟨i,rfl⟩ j h
      refine U.independent _ i j (hull_le (hull_group (withoutD (partD G I) x)) ?_ _ h)
      rintro z (rfl|⟨_,⟨l,rfl⟩,n⟩)
      · exact (hull_group (withoutD (partD G I) x)).one
      exact Cyclic.seed ⟨l,fun e => n ⟨e,congrArg φ e⟩⟩
    rintro x _ ⟨i,rfl⟩ j h
    exact ⟨h,r.order x j h⟩
  have j : Single (Closure F S) := Stitch.complete fd p (fun _ r => r.2) sd
    (fun x y z w _ _ => ⟨commutatorElement_eq_one_iff_mul_comm.mpr (a x z),
      commutatorElement_eq_one_iff_mul_comm.mpr (b y w)⟩) m
  have l : Formula (Closure F S) := Closure.formula fd sd
  have g := Closure.plane F S

  let K := Hull (part G I)
  have k : Cyclic.Group K := hull_group (partD _ _)
  let R (x : Point G) (y : Point H) := K x ∧ r.out.val y = x
  have d : Formula R := fun x y => (k.1 x).both (IU16410.DP.eqG (r.out.df y) x)
  have o : Plane R := by
    refine ⟨⟨k.one,r.out.one⟩,?_,?_⟩
    · rintro _ v _ w ⟨h,rfl⟩ ⟨t,rfl⟩
      exact ⟨k.times h t,r.out.times v w⟩
    rintro _ v ⟨h,rfl⟩
    exact ⟨k.inv h,r.out.inverse v⟩
  refine ⟨⟨Closure F S,l,g,j,hull_le (domain l g)
    (fun z i => ⟨φ z,Closure.seed ⟨i,rfl⟩⟩),Closure.le d o ?_ ?_⟩⟩
  · rintro _ _ ⟨rfl,rfl⟩
    exact o.1
  rintro x _ ⟨i,rfl⟩
  exact ⟨Cyclic.seed i,r.back x⟩

end Envelope
end Interval
end IU1636.Relative
