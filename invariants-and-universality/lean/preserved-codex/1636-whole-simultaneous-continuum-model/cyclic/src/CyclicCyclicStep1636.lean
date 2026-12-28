import CyclicHull1636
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
namespace Cyclic
open IU16410 (Sets GroupCode Point DG)
open scoped Classical
open Exponents
variable {G H : GroupCode V} {𝒳 : Type} {𝒞 : V.Ctx 𝒳}
variable {a' b' c' x' y' z' : Point G} {i' j' k' l' : V.N}
variable {B' C' K' : Point G → Prop} {T' : Circle V}

def Insert (K : Point G → Prop) (x y : Point G) := K y ∨ y = x

theorem insertD (d : Definable K') (x : Point G) : Definable (Insert K' x) :=
  fun u => (d u).either (IU16410.DP.eqG u (DG.const _ _))

theorem Combine.group (g : Abelian G) (b : Group K') (p : 0 < i') (t : power x' i' = 1) :
    Group (Combine K' x') := by
  refine ⟨?_,⟨1,b.one,0,by simp⟩,?_,?_⟩
  · intro _ _ _ u
    unfold Combine
    apply IU16410.DP.exG
    apply DP.both (b.1 (DG.read (DF.here _)))
    apply DP.exN
    exact IU16410.DP.eqG u.up.up (by expo1636)
  · rintro _ _ ⟨y,h,i,rfl⟩ ⟨z,k,j,rfl⟩
    refine ⟨_,b.times h k,i+j,?_⟩
    rw [Exponents.add,mul_assoc,mul_assoc,←mul_assoc (power x' i),g (power x' i) z,mul_assoc]
  rintro _ ⟨y,h,i,rfl⟩
  obtain ⟨n,rfl⟩ := i'.pred.resolve_left p.ne'
  have e : power x' n = x'⁻¹ := by
    rw [step] at t
    exact eq_inv_of_mul_eq_one_left t
  exact ⟨_,b.inv h,n*i,by rw [mul,e,inv,mul_inv_rev,g]⟩

theorem insert_hull (g : Abelian G) (d : Definable K') (p : 0 < i') (t : power x' i' = 1) :
    Hull (Insert K' x') = Combine (Hull K') x' := by
  have b := hull_group d
  have w := Combine.group g b p t
  funext y
  apply propext
  constructor
  · refine hull_le w ?_ y
    rintro z (h|rfl)
    · exact ⟨_,seed h,0,by simp⟩
    exact ⟨1,b.one,1,by simp⟩
  rintro ⟨z,h,i,rfl⟩
  have a := hull_group (insertD d x')
  exact a.times (mono (fun _ k => Or.inl k) z h)
    (a.pow (seed (show Insert K' x' x' from .inr rfl)) _)

theorem Separates.direct {q : Arrow G H} (e : Separates B' K' x' q)
    (h : K' (power x' i')) : power x' i' = 1 := e.2.1 _ ((q.pow _ _).symm.trans (e.1 _ h))

theorem Separates.independent (g : Abelian G) (d : Definable K') (h : Independent K')
    (p : 0 < i') (t : power x' i' = 1) {q : Arrow G H} (e : Separates B' (Hull K') x' q) :
    Independent (Insert K' x') := by
  intro y b n v
  by_cases a : y=x'
  · subst y
    apply e.direct
    exact mono (K':=Without (Insert K' x') x') (fun _ j => j.1.resolve_right j.2) _ v
  have m : Hull (Insert (Without K' y) x') (power y n) := by
    refine mono (K':=Without (Insert K' x') y) ?_ _ v
    rintro z ⟨c,w⟩
    exact c.elim (fun u => .inl ⟨u,w⟩) Or.inr
  rw [insert_hull g (withoutD d y) p t] at m
  obtain ⟨z,l,i,o⟩ := m
  have u := b.resolve_right a
  have j := hull_group d
  have k : Hull K' (power x' i) := by
    have f := j.times (j.inv (mono (K':=Without K' y) (fun _ r => r.1) _ l)) (j.pow (seed u) n)
    rwa [o,inv_mul_cancel_left] at f
  rw [e.direct k,mul_one] at o
  exact h y u n (o.symm ▸ l)

end Cyclic
end Interval
end IU1636.Relative
