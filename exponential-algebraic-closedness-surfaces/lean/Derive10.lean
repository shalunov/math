module
public import Field10
@[expose] public section
noncomputable section
open Set Filter Topology
namespace EAC.ResultI.Count.HP.Path
open Local
variable {a : ℝ} {x y : H a} {f g : ℝ → ℂ}

theorem local_eq (h : f =ᶠ[𝓝[>] a] g) :
    ∀ᶠ t in 𝓝[>] a, f =ᶠ[𝓝 t] g := by
  obtain ⟨b,hb,he⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp h
  filter_upwards [Ioo_mem_nhdsGT hb] with t ht
  exact mem_of_superset (Ioo_mem_nhds ht.1 ht.2) he

def diffRaw (z : Raw a) : Raw a :=
  Germ.liftOn z (fun f => raw a (deriv f)) fun _ _ h =>
    raw_eq.mpr ((local_eq h).mono fun _ he => he.deriv_eq)

variable [Tame]

theorem differentiate (hf : Read f) (a : ℝ) :
    ∃ g, Read g ∧ ∀ᶠ t in 𝓝[>] a, HasDerivAt f (g t) t := by
  let r := fun t => (f t).re
  let i := fun t => (f t).im
  have hr : RR r := hf.re
  have hi : RR i := hf.im
  have h₁ : Read (fun t => (deriv r t : ℝ)) := hr.derivative
  have h₂ : Read (fun t => (deriv i t : ℝ)) := hi.derivative
  refine ⟨_,h₁.add (h₂.mul (Read.const Complex.I)),?_⟩
  filter_upwards [hr.eventual Tame.unary a,hi.eventual Tame.unary a] with t h k
  exact (h.hasDerivAt.ofReal_comp.add (k.hasDerivAt.ofReal_comp.mul_const Complex.I)).congr_of_eventuallyEq
    (Eventually.of_forall fun s => (Complex.re_add_im (f s)).symm)

theorem Rep.smooth (hx : Rep x f) : ∀ᶠ t in 𝓝[>] a, DifferentiableAt ℝ f t := by
  obtain ⟨g,hg,hx'⟩ := realize x
  obtain ⟨z,_,hz⟩ := differentiate hg a
  filter_upwards [hz,local_eq ((hx.eq hx').mp rfl)] with t h he
  exact (h.congr_of_eventuallyEq he).differentiableAt

def diff (x : H a) : H a := ⟨diffRaw x.val,by
  obtain ⟨f,hf,hx⟩ := realize x
  obtain ⟨g,hg,h⟩ := differentiate hf a
  exact ⟨g,hg,((raw_eq (g := deriv f)).mpr (h.mono fun _ he => he.deriv.symm)).trans
    (congrArg diffRaw hx.symm)⟩⟩

theorem Rep.dx (hx : Rep x f) : Rep (diff x) (deriv f) := congrArg diffRaw hx
theorem dadd (x y : H a) : diff (x+y) = diff x + diff y := by
  obtain ⟨f,_,hx⟩ := realize x
  obtain ⟨g,_,hy⟩ := realize y
  apply ((hx.add hy).dx.eq (hx.dx.add hy.dx)).mpr
  filter_upwards [hx.smooth,hy.smooth] with t ht ht'
  exact (ht.hasDerivAt.add ht'.hasDerivAt).deriv

theorem dmul (x y : H a) : diff (x*y) = x * diff y + y * diff x := by
  obtain ⟨f,_,hx⟩ := realize x
  obtain ⟨g,_,hy⟩ := realize y
  apply ((hx.mul hy).dx.eq ((hx.mul hy.dx).add (hy.mul hx.dx))).mpr
  filter_upwards [hx.smooth,hy.smooth] with t ht ht'
  exact (ht.hasDerivAt.mul ht'.hasDerivAt).deriv.trans (by ring)

theorem dc (c : ℂ) : diff (algebraMap ℂ (H a) c) = 0 :=
  ((constRep a c).dx.eq (show Rep (0:H a) (fun _ => 0) from rfl)).mpr
    (Eventually.of_forall fun t => (hasDerivAt_const t c).deriv)

def ordinary (a : ℝ) : Derivation ℂ (H a) (H a) :=
  Derivation.mk' { toFun := diff
                   map_add' := dadd
                   map_smul' := by
                     intro c x
                     change diff (c • x) = c • diff x
                     rw [Algebra.smul_def,Algebra.smul_def,dmul,dc,mul_zero,add_zero] }
    (fun x y => dmul x y)

theorem constants_exact (x : H a) :
    ordinary a x = 0 ↔ ∃ c : ℂ, x = algebraMap ℂ (H a) c := by
  constructor
  · intro h
    obtain ⟨f,_,hx⟩ := realize x
    have he := (hx.dx.eq (show Rep (0:H a) (fun _ => 0) from rfl)).mp h
    obtain ⟨b,hb,hs⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (hx.smooth.and he)
    obtain ⟨c,hc⟩ := isOpen_Ioo.exists_is_const_of_deriv_eq_zero
      isPreconnected_Ioo (f := f) (s := Ioo a b)
      (fun _ ht => (hs ht).1.differentiableWithinAt) (fun _ ht => (hs ht).2)
    exact ⟨c,(hx.eq (constRep a c)).mpr (mem_of_superset (Ioo_mem_nhdsGT hb) (fun _ h => hc _ h))⟩
  rintro ⟨c,rfl⟩
  exact dc c

/-- Along the actual lift this works even at the included edge Im log = π. -/
theorem logarithmic (hx : Rep x f) (hy : Rep y g)
    (he : ∀ᶠ t in 𝓝[>] a, g t = Complex.exp (f t)) :
    ordinary a y = y * ordinary a x := by
  apply (hy.dx.eq (hy.mul hx.dx)).mpr
  filter_upwards [hx.smooth,local_eq (g := fun t => Complex.exp (f t)) he,he] with t ht ht' e
  exact (ht.hasDerivAt.cexp.congr_of_eventuallyEq ht').deriv.trans (by rw [e])
end EAC.ResultI.Count.HP.Path
end
