module
public import PfaffSingular14
@[expose] public section
noncomputable section
open Set Filter Topology MvPolynomial
namespace EAC.ResultI.Count.HP.Local.Real14.Pfaff.Lift14
variable {I J : Type} {d:ℕ}
def isolated (Z:Set (Space d)) (x:Space d) := x∈Z ∧ ∀ᶠ z in 𝓝 x,z∈Z→z=x
/-- Arbitrary finite systems, not just square systems. Polynomial tests can
use both transcendental values and all original variables simultaneously.
Multiplicity, degenerate contact, and arbitrary other positive-dimensional
components are permitted. -/
theorem isolated_zeros [Fintype I] [Fintype J] (e f:Bool) (a b:ParamPoly I d) (P:J→ParamPoly I (d+2)) :
    ∃K,∀q,Size (isolated {x|∀j,energy e f (specialise q a) (specialise q b) (specialise q (P j)) x=0}) K := by
  let W := ∑j,(P j)^2
  obtain ⟨K,cap⟩ := minima e f a b W
  refine ⟨K,fun q s hs=>cap q s (fun x hx=>?_)⟩
  let G:=fun j=>energy e f (specialise q a) (specialise q b) (specialise q (P j))
  let E:=energy e f (specialise q a) (specialise q b) (specialise q W)
  have expand (x:Space d) : E x=∑j,(G j x)^2 := by simp only [E,G,W,energy,map_sum,map_pow]
  have nonneg (x:Space d) : 0≤E x := expand x ▸ Finset.sum_nonneg (fun _ _=>sq_nonneg _)
  have iff (x:Space d) : E x=0 ↔ ∀j,G j x=0 := by
    rw [expand];constructor
    · intro zero j
      have le : (G j x)^2≤0 := zero ▸ Finset.single_le_sum (fun k _=>sq_nonneg (G k x)) (Finset.mem_univ j)
      nlinarith [sq_nonneg (G j x)]
    intro allj;simp [allj]
  obtain ⟨hit,alone⟩ := hs x hx
  have ex : E x=0 := (iff x).mpr hit
  filter_upwards [alone] with z hz ne
  change E x<E z
  rw [ex];exact lt_of_le_of_ne (nonneg z) (fun eq=>ne (hz ((iff z).mp eq.symm)))

theorem two_leaf_isolated [Fintype I] [Fintype J] (e f:Bool) (a b u v:ParamPoly I d) (P:J→ParamPoly I d) :
    ∃K,∀q,Size (isolated {x|(∀j,readPoly (P j) q x=0) ∧ readPoly b q x=value e (readPoly a q x) ∧
      readPoly v q x=value f (readPoly u q x)}) K := by
  let Q : Option (Option J)→ParamPoly I (d+2)
    | none=>up b-X 0
    | some none=>up v-X (0:Fin (d+1)).succ
    | some (some j)=>up (P j)
  obtain ⟨K,cap⟩:=isolated_zeros e f a u Q
  refine ⟨K,fun q=>?_⟩
  convert! cap q using 3
  ext x
  let g:=graph e f (specialise q a) (specialise q u) x
  have upx (p:ParamPoly I d) : eval g (specialise q (up p))=readPoly p q x := by rw [up_at,eval_up];rfl
  have first : eval g (specialise q (Q none))=readPoly b q x-value e (readPoly a q x) := by
    change eval g (specialise q (up b-X 0))=_;rw [map_sub,map_sub,upx];simp only [specialise,map_X,eval_X];rfl
  have second : eval g (specialise q (Q (some none)))=readPoly v q x-value f (readPoly u q x) := by
    change eval g (specialise q (up v-X (0:Fin (d+1)).succ))=_;rw [map_sub,map_sub,upx];simp only [specialise,map_X,eval_X];rfl
  change ((∀j,readPoly (P j) q x=0) ∧ _ ∧ _) ↔ ∀j,eval g (specialise q (Q j))=0
  constructor
  · rintro ⟨eq,h,k⟩ (_|(_|j))
    · rw [first,h,sub_self]
    · rw [second,k,sub_self]
    exact (upx _).trans (eq j)
  intro h
  exact ⟨fun j=>(upx (P j)).symm.trans (h (some (some j))),sub_eq_zero.mp (first ▸ h none),
    sub_eq_zero.mp (second ▸ h (some none))⟩
end EAC.ResultI.Count.HP.Local.Real14.Pfaff.Lift14
end
