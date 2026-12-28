import EssentialRatio1636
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
def Exact (b : Bilinear C.G G A.K) :=
  ∀ n : V.N, ∀ h : 0 < n, ∀ x z, power z n = A.p.val x →
    b.val (root C n h) x = A.q.val z

theorem full (t u : Point C.G) :
    ∃ n : V.N, ∃ h : 0 < n, ∃ k i : V.N,
      t = power (root C n h) k ∧ u = power (root C n h) i := by
  obtain ⟨n,a,l⟩ := all_circle C t
  obtain ⟨m,b,r⟩ := all_circle C u
  obtain ⟨k,e⟩ := all_roots C (mul_pos a b) (x:=t)
    (by rw [Exponents.mul,l,Exponents.unit])
  obtain ⟨i,f⟩ := all_roots C (mul_pos a b) (x:=u)
    (by rw [mul_comm,Exponents.mul,r,Exponents.unit])
  exact ⟨_,_,k,i,e,f⟩

theorem fractions : ∃ b : Bilinear C.G G A.K, A.Exact C b := by
  obtain ⟨_,r⟩ := V.defineRel (cross V C.G.carrier G.carrier) A.K.carrier
    (fun z y => A.Ratio C (Heisenberg.left C.G z) (Heisenberg.right G z) (Point.read A.K y))
    (A.ratioD C (leftD DF.here1) (rightD DF.here1) (DG.read (DF.here _)))
  obtain ⟨f,m,e⟩ := select r (fun z _ => by
    obtain ⟨y,h⟩ := A.ratio C (Heisenberg.right G z) (Heisenberg.left C.G z)
    exact ⟨_,y.mem,by rw [Point.read_v];exact h⟩)
  let w := TorsionPairs.eval (G:=C.G) (H:=G) A.K f
  have h (t x) : A.Ratio C t x (w t x) := by
    have s := e _ (pair_mem t.mem x.mem)
    rw [Heisenberg.left,Heisenberg.right,π₀_pair,π₁_pair,Point.read_v,Point.read_v,
      ←ev_map m (pair_mem t.mem x.mem)] at s
    exact s
  have k (x z) (n : V.N) (p : 0 < n) (a : power z n = A.p.val x) (i) :
      w (power (root C n p) i) x = power (A.q.val z) i := by
    apply A.single C (h _ _)
    exact ⟨n,p,i,by rw [root,C.repeat_mark,one_mul];rfl,z,a,rfl⟩
  refine ⟨⟨w,fun x y => TorsionPairs.evalD (DF.const _ _) x y,?_,?_⟩,?_⟩
  · intro t u x
    obtain ⟨n,p,i,j,rfl,rfl⟩ := full C t u
    obtain ⟨z,a⟩ := A.div _ p (A.p.val x)
    rw [←Exponents.add,k x z n p a,k x z n p a,k x z n p a,Exponents.add]
  · intro t x y
    obtain ⟨n,p,i,_,rfl,_⟩ := full C t t
    obtain ⟨z,a⟩ := A.div _ p (A.p.val x)
    obtain ⟨b,d⟩ := A.div _ p (A.p.val y)
    have l : power (z*b) n = A.p.val (x*y) := by rw [prod (A.swap z b),a,d,A.p.times]
    rw [k _ _ _ p l,k _ _ _ p a,k _ _ _ p d,A.q.times,prod (A.comm _ _)]
  intro n p x z a
  simpa only [Exponents.first] using k x z n p a 1
end Ambient
end Essential
end Interval
end IU1636.Relative
