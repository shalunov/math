import ResidueHost1636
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
namespace Truncation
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
open Residue (multiples)
open Summands (Compatible)
variable {q' : Cosets.Quot (multiples G (n'*n')) H} {b : Point H}

variable (q' : Cosets.Quot (multiples G (n'*n')) H)

def Approx (x : Point H) (y : Point G) :=
  Compatible x y ∧ ∃ d k : V.N, ∃ u : Point G,
    Periodic (fun t => t = 1) x d ∧ n'*n' = d*k ∧ q'.sectionAt x = y * power u k

theorem approxD : Formula (Approx q') := by
  intro _ _ _ _ x y
  unfold Approx Summands.Compatible Periodic
  apply DP.both
  · apply DP.allN
    exact (IU16410.DP.eqG (internal_power x.up (DN.read (DF.here _))) (DG.const _ _)).imp
      (IU16410.DP.eqG (internal_power y.up (DN.read (DF.here _))) (DG.const _ _))
  apply DP.exN
  apply DP.exN
  apply IU16410.DP.exG
  apply DP.both
  · apply DP.both
    · exact IU16410.DP.eqG (internal_power x.up.up.up (DN.read DF.here2)) (DG.const _ _)
    apply DP.allN
    apply DP.imp (IU16410.DP.eqG (internal_power x.up.up.up.up (DN.read (DF.here _))) (DG.const _ _))
    apply DP.exN
    exact DP.eqN (DN.read DF.here1) ((DN.read DF.here4).mul (DN.read (DF.here _)))
  apply DP.both (DP.eqN (DN.const _ _) ((DN.read DF.here2).mul (DN.read DF.here1)))
  exact IU16410.DP.eqG (q'.lift_df x.up.up.up)
    (y.up.up.up.mul (internal_power (DG.read (DF.here _)) (DN.read DF.here1)))

theorem lift (a : Abelian G) (e : Exponent H (n'*n')) (x : Point H) :
    ∃ y, Approx q' x y := by
  obtain ⟨d,p⟩ := (trivial H).period x
  obtain ⟨k,h⟩ := p.2 _ (e x)
  have m : multiples G (n'*n') (power (q'.sectionAt x) d) := by
    rw [←q'.kernel,q'.toArrow.pow,q'.back]
    exact p.1
  obtain ⟨u,l⟩ := m
  let y := q'.sectionAt x * (power u k)⁻¹
  have t : power y d = 1 := by
    unfold y
    rw [prod (a _ _),Exponents.inv,←Exponents.mul,mul_comm k,←h,l,mul_inv_cancel]
  refine ⟨y,?_,d,k,u,p,h,(inv_mul_cancel_right _ _).symm⟩
  intro i c
  obtain ⟨j,rfl⟩ := p.2 _ c
  rw [Exponents.mul,t,Exponents.unit]

theorem choose (a : Abelian G) (h : Abelian H) (e : Exponent H (n'*n'))
    (s : Basis (whole H) I) : ∃ r : Arrow H G, ∀ x, part H I x → Approx q' x (r.val x) := by
  obtain ⟨p,t⟩ := V.defineRel H.carrier G.carrier
    (fun x y => Approx q' (Point.read H x) (Point.read G y))
    (approxD q' (DG.read DF.here1) (DG.read (DF.here _)))
  obtain ⟨f,m,l⟩ := select t (fun x _ => by
    obtain ⟨y,c⟩ := lift q' a e (Point.read H x)
    exact ⟨_,y.mem,by rw [Point.read_v];exact c⟩)
  let φ (x : Point H) := Point.read G (V.ev f x.v)
  have b (x : Point H) : Approx q' x (φ x) := by
    unfold φ
    rw [ev_map m x.mem]
    simpa only [Point.read_v] using l _ x.mem
  obtain ⟨r,u⟩ := Summands.assign h a s (φ:=φ) (fun x => DG.read ((DF.const _ f).ev x.val))
    (fun x _ => (b x).1)
  exact ⟨r,fun _ i => by rw [u _ i];exact b _⟩

end Truncation
end Interval
end IU1636.Relative
