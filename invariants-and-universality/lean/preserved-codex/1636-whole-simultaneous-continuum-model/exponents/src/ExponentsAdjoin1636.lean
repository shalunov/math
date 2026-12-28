import ExponentsPlanes1636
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
  {X Y Z A B C D S T R k K o p q r a b f l i j x y t : V.obj}
namespace Interval
open IU1634.Native.Palette (pair_of)
open Face (Within)
variable {U W F L M H I J E u w z n m d e : V.obj}
namespace Exponents
open Multiplication Language Expansion
open IU16410 (Sets GroupCode Point DG)
open scoped Classical
variable {G H : GroupCode V} {𝒳 : Type} {𝒞 : V.Ctx 𝒳}
variable {a' b' c' x' y' : Point G} {i' j' k' l' : V.N}
variable {R' S' : Point G → Point H → Prop} {u' v' z' : Point H}

def delta (x : Point G) (i j : V.N) := power x i * (power x j)⁻¹

def Adjoin (R : Point G → Point H → Prop) (x : Point G) (u : Point H)
    (a : Point G) (b : Point H) :=
  ∃ i j : V.N, R (a * delta x i j) (b * delta u i j)

theorem delta_plus (g : Abelian G) (a b x : Point G) (i j k l : V.N) :
    a*b * delta x (i+k) (j+l) = a*delta x i j * (b*delta x k l) := by
  let _ : CommGroup (Point G) := { (inferInstance : Group (Point G)) with mul_comm := g }
  unfold delta
  rw [add,add,mul_inv_rev]
  ac_rfl

theorem delta_swap (x : Point G) (i j : V.N) : delta x j i = (delta x i j)⁻¹ := by
  rw [delta,delta,mul_inv_rev,inv_inv]

theorem delta_inv (g : Abelian G) (a x : Point G) (i j : V.N) :
    a⁻¹ * delta x j i = (a * delta x i j)⁻¹ := by rw [delta_swap,mul_inv_rev,g]

theorem delta_gap (x : Point G) (i j : V.N) : delta x (i+j) j = power x i := by
  rw [delta,add,mul_inv_cancel_right]

theorem Adjoin.formula (d : Formula R') (x : Point G) (u : Point H) :
    Formula (Adjoin R' x u) := by
  intro 𝒳 𝒞 a b ha hb
  unfold Adjoin delta
  apply DP.exN
  apply DP.exN
  have i := DN.read (DF.here 𝒞) |>.up
  have j := DN.read (DF.here (bindC 𝒞))
  exact d (ha.up.up.mul ((internal_power (DG.const _ x) i).mul
    (internal_power (DG.const _ x) j).inv))
    (hb.up.up.mul ((internal_power (DG.const _ u) i).mul (internal_power (DG.const _ u) j).inv))

theorem Adjoin.le (x : Point G) (u : Point H) (h : R' a' v') : Adjoin R' x u a' v' :=
  ⟨0,0,by simpa [delta] using h⟩

theorem Adjoin.new (p : Plane R') (x : Point G) (u : Point H) : Adjoin R' x u x u :=
  ⟨0,1,by simpa [delta] using p.1⟩

theorem Adjoin.plane (p : Plane R') (g : Abelian G) (h : Abelian H) (x : Point G) (u : Point H) :
    Plane (Adjoin R' x u) := by
  refine ⟨Adjoin.le _ _ p.1,?_,?_⟩
  · rintro a b c d ⟨i,j,f⟩ ⟨k,l,w⟩
    exact ⟨i+k,j+l,by rw [delta_plus g,delta_plus h]; exact p.2.1 _ _ _ _ f w⟩
  rintro a b ⟨i,j,f⟩
  exact ⟨j,i,by rw [delta_inv g,delta_inv h];exact p.2.2 _ _ f⟩

theorem Respects.delta_eq (p : Plane R') (e : Respects R' x' u')
    (a : R' (delta x' i' j') v') : v' = delta u' i' j' := by
  rcases le_total j' i' with h|h
  · obtain ⟨k,rfl⟩ := N.gap h
    rw [add_comm,delta_gap] at a ⊢
    exact e _ _ a
  obtain ⟨k,rfl⟩ := N.gap h
  rw [delta_swap,add_comm,delta_gap] at a ⊢
  have b := p.2.2 _ _ a
  rw [inv_inv] at b
  exact inv_injective (by rw [inv_inv]; exact e _ _ b)

theorem Adjoin.single (p : Plane R') (e : Respects R' x' u') :
    Single (Adjoin R' x' u') := by
  rintro v ⟨i,j,f⟩
  rw [one_mul] at f
  exact mul_right_cancel ((e.delta_eq p f).trans (one_mul _).symm)

theorem Plane.inject (d : Formula R') (h : Plane R') (s : Single R')
    (j : Single (fun y x => R' x y)) (a : ∀ x, Defined R' x) :
    ∃ f, IU16410.Embedding G H f ∧ ∀ x : Point G, R' x (Point.read H (V.ev f x.v)) := by
  obtain ⟨f,m,b⟩ := h.total d s a
  refine ⟨f,⟨m,?_⟩,b⟩
  intro x y hx hy e
  have t : V.ev f x = V.ev f y := by rw [ev_map m.1 hx,ev_map m.1 hy,e]
  have v : R' ⟨x,hx⟩ (Point.read H (V.ev f x)) := b ⟨x,hx⟩
  rw [t] at v
  exact congrArg Point.v (h.flip.equal j v (b ⟨y,hy⟩))

end Exponents
end Interval
end IU1636.Relative
