module
public import StrictComplexAx15
public import Mathlib.Analysis.Meromorphic.Basic
@[expose] public section
noncomputable section
open Set Filter Topology
namespace EAC.ResultI.StrictCone.Mero

abbrev Raw := Germ (𝓝[≠] (0:ℂ)) ℂ
def raw (f : ℂ → ℂ) : Raw := Germ.ofFun f
theorem eq_germ {f g : ℂ → ℂ} : raw f = raw g ↔ f =ᶠ[𝓝[≠] (0:ℂ)] g := Germ.coe_eq

def ringAt : Subring Raw where
  carrier := {x | ∃ f : ℂ → ℂ, MeromorphicAt f 0 ∧ raw f = x}
  zero_mem' := ⟨_,MeromorphicAt.const 0 0,rfl⟩
  one_mem' := ⟨_,MeromorphicAt.const 1 0,rfl⟩
  add_mem' := by rintro _ _ ⟨f,hf,rfl⟩ ⟨g,hg,rfl⟩; exact ⟨_,hf.add hg,rfl⟩
  neg_mem' := by rintro _ ⟨f,hf,rfl⟩; exact ⟨_,hf.neg,rfl⟩
  mul_mem' := by rintro _ _ ⟨f,hf,rfl⟩ ⟨g,hg,rfl⟩; exact ⟨_,hf.mul hg,rfl⟩

abbrev M := ↥ringAt

def germ (f : ℂ → ℂ) (h : MeromorphicAt f 0) : M := ⟨raw f,f,h,rfl⟩

def invM (x : M) : M := ⟨x.val⁻¹,by
  obtain ⟨f,hf,he⟩ := x.property
  exact ⟨_,hf.inv,congrArg Inv.inv he⟩⟩

theorem invert (x : M) (hx : x ≠ 0) : x * invM x = 1 := by
  obtain ⟨f,hf,he⟩ := x.property
  rcases hf.eventually_eq_zero_or_eventually_ne_zero with zero|nz
  · exact (hx (Subtype.ext (he.symm.trans ((eq_germ (g := fun _ => 0)).mpr zero)))).elim
  apply Subtype.ext
  change x.val * x.val⁻¹ = 1
  rw [← he]
  exact (eq_germ (f := fun t => f t * (f t)⁻¹) (g := fun _ => 1)).mpr
    (nz.mono fun _ hn => mul_inv_cancel₀ hn)

instance : Field M where
  __ := (inferInstance : CommRing M)
  inv := invM
  inv_zero := Subtype.ext (show raw (fun _ => (0:ℂ)⁻¹) = raw (fun _ => 0) by simp)
  mul_inv_cancel := invert
  nnqsmul := _
  nnqsmul_def := fun _ _ => rfl
  qsmul := _
  qsmul_def := fun _ _ => rfl

def constants : ℂ →+* M where
  toFun c := germ (fun _ => c) (MeromorphicAt.const _ _)
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

instance : Algebra ℂ M := constants.toAlgebra
instance : CharZero M :=
  ⟨fun a b e => Nat.cast_injective (R := ℂ) (constants.injective (by simpa only [map_natCast] using e))⟩

def draw (x : Raw) : Raw := Germ.liftOn x (fun f => raw (deriv f))
  (fun _ _ eq => eq_germ.mpr eq.nhdsNE_deriv)

def diff (x : M) : M := ⟨draw x.val,by
  obtain ⟨f,hf,he⟩ := x.property
  exact ⟨_,hf.deriv,congrArg draw he⟩⟩

theorem diff_germ (f : ℂ → ℂ) (hf : MeromorphicAt f 0) :
    diff (germ f hf) = germ (deriv f) hf.deriv := rfl

theorem diff_add (x y : M) : diff (x+y) = diff x + diff y := by
  obtain ⟨f,hf,he⟩ := x.property
  obtain ⟨g,hg,hg'⟩ := y.property
  change raw f = x.val at he; change raw g = y.val at hg'
  apply Subtype.ext
  change draw (x.val+y.val) = draw x.val + draw y.val
  rw [← he,← hg']
  apply (eq_germ (f := deriv (f+g)) (g := fun t => deriv f t + deriv g t)).mpr
  filter_upwards [hf.eventually_analyticAt,hg.eventually_analyticAt] with t a b
  exact (a.differentiableAt.hasDerivAt.add b.differentiableAt.hasDerivAt).deriv

theorem diff_mul (x y : M) : diff (x*y) = x * diff y + y * diff x := by
  obtain ⟨f,hf,he⟩ := x.property
  obtain ⟨g,hg,hg'⟩ := y.property
  apply Subtype.ext
  change draw (x.val*y.val) = x.val * draw y.val + y.val * draw x.val
  rw [← he,← hg']
  apply (eq_germ (f := deriv (f*g)) (g := fun t => f t * deriv g t + g t * deriv f t)).mpr
  filter_upwards [hf.eventually_analyticAt,hg.eventually_analyticAt] with t a b
  exact (a.differentiableAt.hasDerivAt.mul b.differentiableAt.hasDerivAt).deriv.trans (by ring)

theorem diff_const (c : ℂ) : diff (algebraMap ℂ M c) = 0 :=
  Subtype.ext ((eq_germ (f := deriv (fun _ : ℂ => c)) (g := fun _ => 0)).mpr
    (.of_forall fun t => (hasDerivAt_const t c).deriv))

def D : Derivation ℂ M M :=
  Derivation.mk' { toFun := diff
                   map_add' := diff_add
                   map_smul' := by
                     intro c x; change diff (c • x) = c • diff x
                     rw [Algebra.smul_def,Algebra.smul_def,diff_mul,diff_const,mul_zero,add_zero] }
    (fun x y => diff_mul x y)

end EAC.ResultI.StrictCone.Mero
end
