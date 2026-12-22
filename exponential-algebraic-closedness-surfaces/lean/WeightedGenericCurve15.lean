module
public import WeightedBoundaryDirection15
@[expose] public section
noncomputable section
open Set HahnSeries
namespace EAC.ResultI.Weighted15
open Count.HP.Path.Relative.Slab
variable {K L:Type} [Field K] [Field L] [Algebra K L]

theorem constant_as_symbol (c:L) (n:ℕ) :
    algebraMap L (ResidueField L n) c=residueMonomial (0:Row n) c :=
  IsScalarTower.algebraMap_apply L (LaurentRing L n) (ResidueField L n) c

theorem boundary_leading_rank (l:ℤ) (ll:l≠0) (v₀ v₁:L)
    (h₀:v₀≠0) (direction:Transcendental K (v₁/v₀)) :
    AlgebraicIndependent K (![residueMonomial (![l]:Row 1) v₀,residueMonomial (![l]:Row 1) v₁]:
      Fin 2→ResidueField L 1) := by
  let x:=residueMonomial (![l]:Row 1) v₀
  have h:=independent_dilates (K:=K) x (scale_transcendental ll v₀ h₀) (v₁/v₀) direction
  have e:x * algebraMap L (ResidueField L 1) (v₁/v₀)=residueMonomial (![l]:Row 1) v₁ := by
    rw [constant_as_symbol,show x=residueMonomial (![l]:Row 1) v₀ from rfl,residue_mul,add_zero]
    congr 1
    field_simp
  rw [e] at h
  exact h

def curveFraction (u:MvPowerSeries (Fin 1) L) (a:ℤ) : CompletedFrac L 1 :=
  signedFraction u (Finsupp.single 0 (-a).toNat) (Finsupp.single 0 a.toNat)

theorem curve_initial (u:MvPowerSeries (Fin 1) L) (hu:MvPowerSeries.coeff 0 u≠0) (a:ℤ) :
    let φ:=physicalEmbedding (K:=L) (fun _:Fin 1=>1) (fun _=>one_ne_zero)
    (φ (curveFraction u a)).orderTop=(-(a:ℤ):ℤ) ∧
    (φ (curveFraction u a)).leadingCoeff=residueMonomial (![-a]:Row 1) (MvPowerSeries.coeff 0 u) := by
  have h:= physical_initial (fun _:Fin 1=>1) (fun _=>one_ne_zero) u hu
    (Finsupp.single 0 (-a).toNat) (Finsupp.single 0 a.toNat)
  refine ⟨h.1.trans (congrArg (WithTop.some : ℤ→WithTop ℤ) ?_),?_⟩
  · simp [Finsupp.weight_single];omega
  · rw [curveFraction,h.2];congr 1
    ext i;fin_cases i;simp [exps,Finsupp.single_apply];omega

/-- The positive order case at the generic boundary curve: one freely
varying projective ratio together with its independent dilation gives
full fast rank two; any slow row of positive maximal order remains
nonconstant, all computed on the same actual one-parameter branch. -/
theorem generic_curve_two_scale {k l:ℕ} (hk:0<k) (gap:k<l)
    (u v₀ v₁:MvPowerSeries (Fin 1) L) (hu:MvPowerSeries.coeff 0 u≠0)
    (h₀:MvPowerSeries.coeff 0 v₀≠0) (h₁:MvPowerSeries.coeff 0 v₁≠0)
    (direction:Transcendental K (MvPowerSeries.coeff 0 v₁/MvPowerSeries.coeff 0 v₀)) :
    let φ:=physicalEmbedding (K:=L) (fun _:Fin 1=>1) (fun _=>one_ne_zero)
    let τ:Branch L 1:=HahnSeries.single 1 1
    let x:=τ^l*φ (curveFraction v₀ l)
    let y:=τ^l*φ (curveFraction v₁ l)
    let s:=τ^k*φ (curveFraction u k)
    x.orderTop=0 ∧ y.orderTop=0 ∧ s.orderTop=0 ∧
      AlgebraicIndependent K (![x.coeff 0,y.coeff 0]:Fin 2→ResidueField L 1) ∧
      Transcendental K (s.coeff 0) := by
  have f:=curve_initial v₀ h₀ (l:ℤ)
  have g:=curve_initial v₁ h₁ (l:ℤ)
  have a:=curve_initial u hu (k:ℤ)
  have fx:=rescale_initial _ (k:=l) f.1
  have gy:=rescale_initial _ (k:=l) g.1
  have az:=rescale_initial _ (k:=k) a.1
  refine ⟨fx.1,gy.1,az.1,?_,?_⟩
  · rw [fx.2,gy.2,f.2,g.2]
    exact boundary_leading_rank _ (by exact neg_ne_zero.mpr (by exact_mod_cast (hk.trans gap).ne')) _ _ h₀ direction
  · rw [az.2,a.2]
    exact (scale_transcendental (by exact neg_ne_zero.mpr (by exact_mod_cast hk.ne')) _ hu).of_tower_top K

end EAC.ResultI.Weighted15
end
