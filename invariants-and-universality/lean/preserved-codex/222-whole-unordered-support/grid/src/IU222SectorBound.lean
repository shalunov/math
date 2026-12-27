import IU222SectorPack
open IU16410 IU823FO IU821FO IU221FO Classical
noncomputable section
namespace IU222FO.Decode
open IU222FO.Dyadic IU223FO.Slice IU823FO.Machine IU222FO.CertifiedRecoding
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 5600


namespace Switch
set_option maxHeartbeats 8000000
variable {T L : N M → Real M → N M} {f g : Fn M} {k n b d i j p q a : N M}
    {G : M.obj} {x C E r s u v w : Real M} {P Q : Real M → Prop}
    {Y F : Real M → Real M}


open IU863.Labels.Walsh Lean.Grind.OrderedRing
set_option maxHeartbeats 12000000
variable {m c h : N M} {A₀ B₀ : Real M → Z M}


def warp (d p m : N M) (C : Real M → Z M) (j : N M) (s : Real M) :=
  C s - C (dual (plus d j) p m s)

def budget (d p m : N M) (C : Real M → Z M) :=
  sum (eight M) (fun j => energy m (warp d p m C j))

theorem warpD (d p m : N M) (c : ZR A₀) : Family (warp d p m A₀) :=
  fun _ _ _ _ j s => (c s).sub ((dual_family d p m c) j s)

theorem compare_mass (d p m : N M) (c : ZR A₀) (j : N M) :
    mass m (marked d p m A₀) ≤
      2 * (mass m (leaving d p m A₀ j) + energy m (warp d p m A₀ j)) := by
  have x := (leavingD d p m c).atNat j
  have y := (warpD d p m c).atNat j
  unfold energy
  rw [← massAdd m x (y.mul y),← massMul m (x.add (y.mul y))]
  refine massLe m (markedR d p m c) ((zrC _).mul (x.add (y.mul y))) ?_
  intro s
  simp only [leaving,marked,warp]
  let a := A₀ s
  let b := A₀ (dual (plus d j) p m s)
  by_cases h : Sector d p m s
  · rw [one_yes h,one_yes h]
    have := poly b (a-b)
    dsimp [a,b] at this
    grind
  rw [one_no h,one_no h]
  have := IU863.Labels.Walsh.square (a-b)
  dsimp [a,b] at this
  grind

theorem sector_bound (d p : N M) (c : ZR A₀) (v : Flat m A₀) :
    8 * mass m (marked d p m A₀) ≤ 2 * (energy m A₀ + budget d p m A₀) := by
  have x := (leavingD d p m c).integral m
  have y := warpD d p m c
  have z : ZI (fun j => energy m (warp d p m A₀ j)) := (y.mul y).integral m
  have h := sumLe (n:=eight M) (ziC _) ((ziC 2).mul (x.add z))
    (fun j _ => compare_mass d p m c j)
  have e : num (eight M) = 8 := by simp only [eight,four,twice,nadd,n1]; grind
  rw [sumC,e,sumMul _ (x.add z),sumAdd _ x z] at h
  have := pack d p c v
  unfold budget
  grind

end Switch
end IU222FO.Decode
