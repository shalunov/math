import EssentialOrder1636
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
namespace Essential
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

open Stitch
variable (B₁ : Sparse.Sum C.G I)

theorem atom (b : V.mem i I) (x : Point C.G) : Same x (B₁.atom i x) := by
  let q := B₁.axis i
  intro n
  change power x n = 1 ↔ power (q.val x) n = 1
  rw [←q.pow]
  constructor
  · intro a
    rw [a,q.one]
  intro a
  have t := congrArg (fun z => B₁.get z i) a
  change B₁.get (B₁.atom i _) i = B₁.get 1 i at t
  rwa [B₁.at_atom _ _ b,ite_eq_left rfl,B₁.one b] at t

theorem forward (g : Abelian G) (u : Independent (part G I))
    {φ : Point G → Point C.G}
    (d : ∀ {𝒳 : Type} {𝒞 : V.Ctx 𝒳} {x : 𝒳 → Point G}, DG 𝒞 x → DG 𝒞 (fun t => φ (x t)))
    (v : ∀ x, part G I x → Same x (φ x)) :
    ∃ p : Arrow G B₁.H, ∀ x, part G I x → p.val x = B₁.atom x.v (φ x) := by
  let S (x : Point G) (y : Point B₁.H) := part G I x ∧ y = B₁.atom x.v (φ x)
  have f : Formula S := fun x y => (Cyclic.partD _ _ x).both (IU16410.DP.eqG y (B₁.atomD x.val (d x)))
  have e : Separate (fun t => t=1) S := by
    rintro x y ⟨i,rfl⟩ n t
    apply u _ i n
    refine hull_le (hull_group (withoutD (Cyclic.partD G I) x)) ?_ _ t
    rintro z (rfl|⟨_,⟨l,rfl⟩,m⟩)
    · exact (hull_group (withoutD (Cyclic.partD G I) x)).one
    exact Cyclic.seed ⟨l,fun k => m (by rw [k];exact ⟨rfl,rfl⟩)⟩
  obtain ⟨p,j⟩ := assign g B₁.abelian (div_sum B₁ C.divisible) f e (by
    rintro x _ ⟨a,rfl⟩ n
    exact (v x a n).trans (atom B₁ a _ n))
  exact ⟨p,fun x i => j _ _ ⟨i,rfl⟩⟩

theorem back (a : Abelian D) (v : Divisible D) (f : Arrow G D) (j : Function.Injective f.val)
    {φ : Point G → Point C.G}
    (d : ∀ {𝒳 : Type} {𝒞 : V.Ctx 𝒳} {x : 𝒳 → Point G}, DG 𝒞 x → DG 𝒞 (fun t => φ (x t)))
    (u : ∀ x, part G I x → Same x (φ x)) :
    ∃ p : Arrow B₁.H D, ∀ x : Point G, part G I x → p.val (B₁.atom x.v (φ x)) = f.val x := by
  let S (x : Point B₁.H) (y : Point D) := ∃ z : Point G, part G I z ∧
    x = B₁.atom z.v (φ z) ∧ y = f.val z
  have b : Formula S := by
    intro _ _ _ _ x y
    apply IU16410.DP.exG
    exact (Cyclic.partD _ _ (DG.read (DF.here _))).both
      ((IU16410.DP.eqG x.up (B₁.atomD (DG.read (G:=G) (DF.here _)).val (d (DG.read (DF.here _))))).both
        (IU16410.DP.eqG y.up (f.df (DG.read (DF.here _)))))
  have e : Separate (fun t => t=1) S := by
    rintro _ _ ⟨z,i,rfl,rfl⟩ n t
    have k := kernel (proj B₁ (i:=z.v) i)
    have m : B₁.get (power (B₁.atom z.v (φ z)) n) z.v = 1 := by
      refine hull_le k ?_ _ t
      rintro _ (rfl|⟨_,⟨w,_,rfl,rfl⟩,o⟩)
      · exact k.one
      have r : z.v ≠ w.v := fun h => o (by rw [Point.ext h];exact ⟨rfl,rfl⟩)
      change B₁.get _ z.v = _
      rw [B₁.at_atom _ _ i,ite_eq_right r]
    rw [powers _ i,B₁.at_atom _ _ i,ite_eq_left rfl] at m
    exact (atom B₁ i _ n).mp m
  obtain ⟨p,r⟩ := assign B₁.abelian a v b e (by
    rintro _ _ ⟨z,i,rfl,rfl⟩ n
    rw [←f.pow,←f.one,j.eq_iff]
    exact ((u _ i n).trans (atom B₁ i _ n)).symm)
  exact ⟨p,fun x i => r _ _ ⟨x,i,rfl,rfl⟩⟩
end Essential
end Interval
end IU1636.Relative
