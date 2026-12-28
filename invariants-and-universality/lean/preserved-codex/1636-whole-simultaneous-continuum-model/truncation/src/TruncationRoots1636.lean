import TruncationLift1636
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

variable (q' : Cosets.Quot (multiples G (n'*n')) H) (f' : Arrow G D) (p' : Arrow H G)

def Root (x : Point H) (z : Point D) :=
  Compatible x z ∧ f'.val (q'.sectionAt x) = f'.val (p'.val x) * power z n'

theorem rootD : Formula (Root q' f' p') := by
  intro _ _ _ _ x y
  apply DP.both
  · apply DP.allN
    exact (IU16410.DP.eqG (internal_power x.up (DN.read (DF.here _))) (DG.const _ _)).imp
      (IU16410.DP.eqG (internal_power y.up (DN.read (DF.here _))) (DG.const _ _))
  exact IU16410.DP.eqG (f'.df (q'.lift_df x))
    ((f'.df (p'.df x)).mul (internal_power y (DN.const _ _)))

theorem root (v : Divisible D) (u : 0 < n') (f : ∀ x, power (f'.val x) n' = 1)
    (x : Point H) (a : Approx q' x (p'.val x)) : ∃ z, Root q' f' p' x z := by
  obtain ⟨_,d,k,y,t,e,h⟩ := a
  obtain ⟨z,s⟩ := v n' u (f'.val y)
  have b : power (power z k) d = 1 := by
    rw [←Exponents.mul,mul_comm k,←e,Exponents.mul,s,f]
  refine ⟨power z k,?_,?_⟩
  · intro i l
    obtain ⟨j,rfl⟩ := t.2 i l
    rw [Exponents.mul,b,Exponents.unit]
  rw [h,f'.times,f'.pow,←Exponents.mul,mul_comm k,Exponents.mul,s]

theorem correcting (g : Abelian H) (d : Abelian D) (v : Divisible D)
    (u : 0 < n') (f : ∀ x, power (f'.val x) n' = 1)
    (s : Basis (whole H) I) (a : ∀ x, part H I x → Approx q' x (p'.val x)) :
    ∃ r : Arrow H D, ∀ x, part H I x → Root q' f' p' x (r.val x) := by
  obtain ⟨p,t⟩ := V.defineRel I D.carrier
    (fun x y => Root q' f' p' (Point.read H x) (Point.read D y))
    (rootD q' f' p' (DG.read DF.here1) (DG.read (DF.here _)))
  obtain ⟨k,m,l⟩ := select t (fun x h => by
    let y : Point H := ⟨_,s.1 _ h⟩
    obtain ⟨z,b⟩ := root q' f' p' v u f y (a _ h)
    change ∃ z, V.mem z D.carrier ∧ Root q' f' p' (Point.read H y.v) (Point.read D z)
    exact ⟨_,z.mem,by rw [Point.read_v,Point.read_v];exact b⟩)
  let φ (x : Point H) := Point.read D (V.ev k x.v)
  have b (x : Point H) (i : part H I x) : Root q' f' p' x (φ x) := by
    unfold φ
    rw [ev_map m i]
    simpa only [Point.read_v] using l _ i
  obtain ⟨r,c⟩ := Summands.assign g d s (φ:=φ) (fun x => DG.read ((DF.const _ k).ev x.val))
    (fun x i => (b x i).1)
  exact ⟨r,fun _ i => by rw [c _ i];exact b _ i⟩

end Truncation
end Interval
end IU1636.Relative
