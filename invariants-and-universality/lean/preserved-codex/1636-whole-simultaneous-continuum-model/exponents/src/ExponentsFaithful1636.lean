import ExponentsMarkers1636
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
variable {base valid clean : Point G → Point H → Prop}
variable {D' : Tree V} {T' : Circle V} {C' : Cube T'.G D'.nodes} {L' : Paths G}

variable {R : Point G → Point C'.H → Prop}

def Reserved (L : Paths G) (C : Cube T'.G D'.nodes) (R : Point G → Point C.H → Prop) :=
  ∀ x y, R x y → ∀ z, ¬Defined R z → Quiet L C z y

theorem lift_period (p : Plane R) (r : Reserved L' C' R) (e : Period R x' i') :
    ∃ y : Point C'.H, R (power x' i') (power y i') ∧
      ∀ z, ¬Defined R z → Quiet L' C' z y := by
  by_cases a : i'=0
  · subst i'
    exact ⟨1,by rw [start,start];exact p.1,fun z _ => Quiet.one _ _ z⟩
  obtain ⟨u,g⟩ := e.1
  obtain ⟨y,h,v⟩ := C'.extract T'.divisible i' (N.pos a) u
  exact ⟨y,h.symm ▸ g,fun z b => (r _ _ g z b).follows v⟩

theorem new_point (m : Formula R) (p : Plane R) (s : Single R)
    (j : Single (fun y x => R x y)) (r : Reserved L' C' R) (a : ¬ Defined R x') :
    ∃ y : Point C'.H, Respects R x' y ∧ Respects (fun u t => R t u) y x' ∧
      ∀ z, ¬Defined R z → z ≠ x' → Quiet L' C' z y := by
  obtain ⟨d,e⟩ := p.period m x'
  obtain ⟨u,t,h⟩ := lift_period p r e
  obtain ⟨v,b,l,k⟩ := marker L' C' x' d
  have f : R (power x' d) (power (u*v) d) := by
    rw [prod (C'.swap _ _),b,mul_one]
    exact t
  refine ⟨u*v,e.respects m p s f,?_,fun z g w => (h z g).times (l z w)⟩
  intro i x c
  have y := r _ _ c x' a
  rw [prod (C'.swap _ _),C'.swap] at y
  obtain ⟨n,w⟩ := k i (y.cancel ((h x' a).pow i))
  have g := p.pow m f n
  rw [←mul,←mul,←w] at g
  exact p.flip.equal j c g

theorem inserted (m : Formula R) (p : Plane R) (s : Single R) (g : Abelian G)
    (j : Single (fun y x => R x y)) (r : Reserved L' C' R) (a : ¬ Defined R x') :
    ∃ y : Point C'.H, Plane (Adjoin R x' y) ∧ Single (Adjoin R x' y) ∧
      Single (fun u t => Adjoin R x' y t u) ∧ Reserved L' C' (Adjoin R x' y) := by
  obtain ⟨y,u,v,b⟩ := new_point m p s j r a
  refine ⟨y,Adjoin.plane p g C'.swap _ _,Adjoin.single p u,Adjoin.single p.flip v,?_⟩
  rintro x w ⟨i,k,f⟩ z n
  have q : ¬Defined R z := fun ⟨t,e⟩ => n ⟨_,Adjoin.le _ _ e⟩
  have h : z ≠ x' := by
    rintro rfl
    exact n ⟨_,Adjoin.new p _ _⟩
  exact (r _ _ f z q).cancel ((b _ q h).with_delta _ _)

end Exponents
end Interval
end IU1636.Relative
