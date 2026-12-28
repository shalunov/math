import BasicApproximate1636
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
namespace Basic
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

structure Prescription (R : Point G → Point H → Prop) : Prop where
  code : Formula R
  laws : Plane R
  unique : Single R
  defined : ∀ x, Tor x → Defined R x
  only : ∀ x y, R x y → Tor x

theorem divisibility (u : 0 < n) (s : Tor (power x n)) : Tor x := by
  obtain ⟨m,a,b⟩ := s
  exact ⟨_,mul_pos u a,by rw [Exponents.mul,b]⟩

theorem Prescription.zero (j : Prescription R) (u : 0 < n) (e : Exponent H n)
    (x : Point G) (y : Point H) (b : R x y) (t : multiples G n x) : y = 1 := by
  obtain ⟨z,rfl⟩ := t
  obtain ⟨v,a⟩ := j.defined _ (divisibility u (j.only _ _ b))
  exact (j.laws.equal j.unique b (j.laws.pow j.code a n)).trans (e v)

theorem extend_bounded (g : Abelian G) (u : 0 < n) (e : Exponent H n)
    (j : Prescription R) : ∃ p : Arrow G H, ∀ x y, R x y → p.val x = y := by
  obtain ⟨Q,q,v,_,w⟩ := Residue.quotient g n
  let S (x : Point G) (y : Point Q) := q.val x = y
  have k : Formula S := fun x y => IU16410.DP.eqG (q.df x) y
  have b : Plane S := by
    refine ⟨q.toArrow.one,?_,?_⟩
    · rintro _ _ _ _ rfl rfl
      exact q.times _ _
    rintro _ _ rfl
    exact q.toArrow.inverse _
  obtain ⟨p,l,a⟩ := approximate g v u w k b (fun x => ⟨_,rfl⟩)
  let T x y := ∃ t, R t y ∧ q.val x = q.val t * p.val x
  have d : Formula T := by
    intro _ _ _ _ x y
    apply IU16410.DP.exG
    exact (j.code (DG.read (DF.here _)) y.up).both
      (IU16410.DP.eqG (q.df x.up) ((q.df (DG.read (DF.here _))).mul (p.df x.up)))
  have o : Plane T := by
    let _ : CommGroup (Point Q) := { (inferInstance : _root_.Group (Point Q)) with mul_comm := v }
    refine ⟨⟨1,j.laws.1,by rw [p.one,mul_one]⟩,?_,?_⟩
    · rintro x y z r ⟨t,i,m⟩ ⟨k,d,n⟩
      refine ⟨t*k,j.laws.2.1 _ _ _ _ i d,?_⟩
      rw [q.times,p.times,q.times,m,n]
      ac_rfl
    rintro x y ⟨t,i,m⟩
    exact ⟨t⁻¹,j.laws.2.2 _ _ i,by rw [q.toArrow.inverse,q.toArrow.inverse,p.inverse,m,mul_inv_rev,v]⟩
  have s : Single T := by
    rintro y ⟨t,i,z⟩
    rw [q.toArrow.one,p.one,mul_one] at z
    exact j.zero u e t y i ((q.kernel _).mp z.symm)
  have r (x) : Defined T x := by
    obtain ⟨t,y,i,z,m⟩ := a x
    obtain ⟨k,n⟩ := j.defined _ i
    exact ⟨k,t,n,by rw [←show q.val y = p.val x from m,←q.times,z]⟩
  obtain ⟨p',c⟩ := Guest.total d o s r
  exact ⟨p',fun x y i => c x y ⟨x,i,by rw [l _ (j.only _ _ i),mul_one]⟩⟩
end Basic
end Interval
end IU1636.Relative
