import EssentialFractions1636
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

namespace Ambient
variable (A : Ambient G) (C : Circle V)

def unitAt (n : V.N) := Point.read C.G (fraction 1 n)
theorem unit_eq (a : 0 < n') : unitAt C n' = root C n' a := Point.read_v (root C n' a)

variable (w : Bilinear C.G G D)
def Pairs (x : Point A.K) (y : Point D) :=
  ∃ n : V.N, 0 < n ∧ ∃ z : Point A.H, ∃ u : Point G,
    A.q.val z = x ∧ power z n = A.p.val u ∧ w.val (unitAt C n) u = y

theorem pairsD : Formula (A.Pairs C w) := by
  intro _ _ _ _ x y
  apply DP.exN
  apply DP.both (DP.ltN (DN.const _ _) (DN.read (DF.here _)))
  apply IU16410.DP.exG
  apply IU16410.DP.exG
  apply DP.both (IU16410.DP.eqG (A.q.df (DG.read DF.here1)) x.up.up.up)
  apply DP.both (IU16410.DP.eqG (internal_power (DG.read DF.here1) (DN.read DF.here2))
    (A.p.df (DG.read (DF.here _))))
  exact IU16410.DP.eqG (w.df (DG.read (fractionD (DN.const _ _) (DN.read DF.here2)))
    (DG.read (DF.here _))) y.up.up.up

theorem scaled (e : 0 < n') (h : 0 < i') (l : n'=i'*j') (x : Point G) :
    w.val (unitAt C n') (power x j') = w.val (unitAt C i') x := by
  rw [unit_eq _ e,unit_eq _ h]
  exact ((Residue.right w _).pow x j').trans (((Residue.left w x).pow _ j').symm.trans
    (congrArg (fun z => w.val z x) (root_division C e h (l.trans (mul_comm _ _)))))

theorem plane : Plane (A.Pairs C w) := by
  refine ⟨⟨1,zero_lt_one,1,1,A.q.toArrow.one,(Exponents.unit _).trans A.p.one.symm,
    (Residue.right w _).one⟩,?_,?_⟩
  · rintro _ _ _ _ ⟨n,a,z,u,rfl,e,rfl⟩ ⟨m,b,t,v,rfl,f,rfl⟩
    refine ⟨_,mul_pos a b,z*t,power u m*power v n,A.q.times _ _,?_,?_⟩
    · rw [prod (A.swap z t),Exponents.mul,e,mul_comm n m,Exponents.mul,f,
        A.p.times,A.p.pow,A.p.pow]
    rw [w.right,scaled C w (mul_pos a b) a rfl,scaled C w (mul_pos a b) b (mul_comm _ _)]
  rintro _ _ ⟨n,a,z,u,rfl,e,rfl⟩
  exact ⟨n,a,z⁻¹,u⁻¹,A.q.toArrow.inverse _,by rw [Exponents.inv,e,A.p.inverse],
    (Residue.right w _).inverse _⟩

theorem single_pair : Single (A.Pairs C w) := by
  rintro _ ⟨n,a,z,u,e,h,rfl⟩
  obtain ⟨v,_,rfl⟩ := (A.q.kernel _).mp e
  rw [←A.p.pow] at h
  rw [←A.inj h,unit_eq _ a]
  exact ((Residue.right w _).pow v n).trans (((Residue.left w v).pow _ n).symm.trans
    ((congrArg (fun z => w.val z v) (C.exact_order _ a).1).trans (Residue.left w v).one))
end Ambient
end Essential
end Interval
end IU1636.Relative
