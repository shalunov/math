import HeisenbergOrdered1636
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
namespace Heisenberg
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
  {P₃ : Presentation V D'.carrier} {N g h u v : V.obj}
open scoped commutatorElement
open Cosets
variable {T' W' : GroupCode V} {D : GroupCode V}
variable {b' : Bilinear G G D} {u' v' w' : Point D}
variable {A' : Twist b'} {K' : Point G → Prop} {c' : Character K' D}
variable {L' : Cube D G.carrier} {m' : Bilinear G G D}

variable (L' : Cube D G.carrier)
def Linear (z : Point L'.H) :=
  ∀ x y : Point G, L'.get z (x*y).v = L'.get z x.v * L'.get z y.v

theorem linearD {u : 𝒳 → Point L'.H} (a : DG 𝒞 u) :
    DP 𝒞 (fun t => Linear L' (u t)) := by
  unfold Linear
  apply IU16410.DP.allG
  apply IU16410.DP.allG
  exact IU16410.DP.eqG (L'.df a.up.up ((DG.read DF.here1).mul (DG.read (DF.here _))).val)
    ((L'.df a.up.up (DG.read (G:=G) DF.here1).val).mul
      (L'.df a.up.up (DG.read (G:=G) (DF.here _)).val))

theorem linear (a : Abelian D) : Cyclic.Group (Linear L') := by
  refine ⟨fun u => linearD _ u,?_,?_,?_⟩
  · intro x y
    rw [L'.one (x*y).mem,L'.one x.mem,L'.one y.mem,one_mul]
  · intro x y i j u v
    rw [L'.times (u*v).mem,i,j,L'.times u.mem,L'.times v.mem,mul_assoc,mul_assoc,
      ←mul_assoc _ (L'.get y u.v),a (L'.get x v.v),mul_assoc]
  intro x i u v
  rw [L'.inverse (u*v).mem,i,L'.inverse u.mem,L'.inverse v.mem,mul_inv_rev,a]

def Row (b : Bilinear G G D) (f I : V.obj) (x : Point G) (z : Point L'.H) :=
  Linear L' z ∧ ∀ y, part G I y → L'.get z y.v = slice b f x y

theorem rowD (b : Bilinear G G D) (f I : V.obj) : Formula (Row L' b f I) := by
  intro _ _ _ _ x z
  apply DP.both (linearD _ z)
  apply IU16410.DP.allG
  exact (partD G I (DG.read (DF.here _))).imp (IU16410.DP.eqG
    (L'.df z.up (DG.read (G:=G) (DF.here _)).val) (sliceD x.up (DG.read (DF.here _))))

theorem rows (a : Abelian G) (d : Abelian D) (s : Basis (whole G) I)
    (b : Bilinear G G D) (f : V.obj) (x : Point G) : ∃ z, Row L' b f I x z := by
  obtain ⟨q,t⟩ := Summands.assign a d s (φ:=slice b f x)
    (fun h => sliceD (DG.const _ _) h) (fun y _ k e => sliced b f x y k (.inr e))
  obtain ⟨z,e⟩ := L'.assemble (fun y => q.val (Point.read G y)) (fun y => (q.df (DG.read y)).val)
  have v (y : Point G) : L'.get z y.v = q.val y := by rw [e _ y.mem,Point.read_v]
  exact ⟨z,fun u w => by rw [v,v,v,q.times],fun y h => (v _).trans (t _ h)⟩

end Heisenberg
end Interval
end IU1636.Relative
