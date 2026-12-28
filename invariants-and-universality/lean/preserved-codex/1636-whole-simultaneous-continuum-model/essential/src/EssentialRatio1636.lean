import EssentialEnvelope1636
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
def Ratio (t : Point C.G) (x : Point G) (y : Point A.K) :=
  ∃ n : V.N, 0 < n ∧ ∃ k : V.N, t.v = fraction k n ∧
    ∃ z : Point A.H, power z n = A.p.val x ∧ y = power (A.q.val z) k

theorem ratioD {t : 𝒳 → Point C.G} {x : 𝒳 → Point G} {y : 𝒳 → Point A.K}
    (a : DG 𝒞 t) (b : DG 𝒞 x) (c : DG 𝒞 y) :
    DP 𝒞 (fun u => A.Ratio C (t u) (x u) (y u)) := by
  apply DP.exN
  apply DP.both (DP.ltN (DN.const _ _) (DN.read (DF.here _)))
  apply DP.exN
  apply DP.both (DP.eq a.val.up.up (fractionD (DN.read (DF.here _)) (DN.read DF.here1)))
  apply IU16410.DP.exG
  exact (IU16410.DP.eqG (internal_power (DG.read (DF.here _)) (DN.read DF.here2))
    (A.p.df b.up.up.up)).both (IU16410.DP.eqG c.up.up.up
      (internal_power (A.q.df (DG.read (DF.here _))) (DN.read DF.here1)))

theorem ratio (x : Point G) (t : Point C.G) : ∃ y, A.Ratio C t x y := by
  obtain ⟨k,n,h,e⟩ := C.repr t
  obtain ⟨z,b⟩ := A.div _ h (A.p.val x)
  exact ⟨_,n,h,k,e,z,b,rfl⟩

theorem kills {x : Point G} {z : Point A.H} (e : power z i' = A.p.val x) :
    power (A.q.val z) i' = 1 := by
  rw [←A.q.toArrow.pow,e,A.q.kernel]
  exact ⟨x,True.intro,rfl⟩

theorem amplify {x : Point G} {z b : Point A.H} (u : 0 < i') (e : power z i' = A.p.val x)
    (h : power b (i'*j') = A.p.val x) : power b j' = z :=
  Rational.cancel A.swap A.clear u (by rw [←Exponents.mul,mul_comm,h,e])

theorem combine {t : Point C.G} {x : Point G} {y : Point A.K}
    {z : Point A.H} {n m : V.N} (u : 0 < n) (v : 0 < m)
    (e : power z n = A.p.val x) (k : V.N) (a : t.v = fraction k n)
    (l : y = power (A.q.val z) k)
    {b : Point A.H} (h : power b (n*m) = A.p.val x) :
    t = power (root C (n*m) (mul_pos u v)) (m*k) ∧ y = power (A.q.val b) (m*k) := by
  constructor
  · rw [Exponents.mul,root_division C (mul_pos u v) u (mul_comm _ _),root,C.repeat_mark,one_mul]
    exact Point.ext a
  rw [Exponents.mul,←A.q.toArrow.pow,A.amplify u e h,l]

theorem single {t : Point C.G} {x : Point G} {y w : Point A.K}
    (a : A.Ratio C t x y) (b : A.Ratio C t x w) : y=w := by
  obtain ⟨n,u,k,d,z,e,j⟩ := a
  obtain ⟨m,v,i,l,p,f,s⟩ := b
  obtain ⟨r,h⟩ := A.div _ (mul_pos u v) (A.p.val x)
  obtain ⟨a,c⟩ := A.combine C (t:=t) u v e k d j h
  have h' := h
  rw [mul_comm n m] at h'
  obtain ⟨b,g⟩ := A.combine C (t:=t) v u f i l s h'
  have q₁ : root C (m*n) (mul_pos v u) = root C (n*m) (mul_pos u v) :=
    Point.ext (congrArg (fraction (1 : V.N)) (mul_comm m n))
  rw [q₁] at b
  have q : Summands.Compatible (root C (n*m) (mul_pos u v)) (A.q.val r) := by
    intro w d
    obtain ⟨l,rfl⟩ := (C.exact_order _ (mul_pos u v)).mult (mul_pos u v) d
    rw [Exponents.mul,A.kills h,Exponents.unit]
  exact c.trans ((Summands.coincide q (a.symm.trans b)).trans g.symm)
end Ambient
end Essential
end Interval
end IU1636.Relative
