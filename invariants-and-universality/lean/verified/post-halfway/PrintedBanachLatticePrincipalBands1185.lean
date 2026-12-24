import Mathlib.Analysis.Normed.Module.WeakDual
import Mathlib.Analysis.Normed.Operator.Completeness
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Algebra.Module.Spaces.WeakDual
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Normed.Operator.NormedSpace
import Mathlib.Algebra.Order.Module.Defs
import Mathlib.Tactic.Abel
import Mathlib.Analysis.Normed.Order.Lattice
import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Topology.Instances.RealVectorSpace
import Mathlib.Tactic.Linarith

noncomputable section
open Set
namespace InvariantsAndUniversality.MeasureGeometry.RieszKantorovich

variable {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [Lattice Z] [IsOrderedAddMonoid Z] [HasSolidNorm Z]

/-- The literal Riesz–Kantorovich positive-part supremum on the positive cone. -/
def rkPositiveValue (f : Z→L[ℝ] ℝ) (x : Z) : ℝ :=
  sSup (f '' Icc 0 x)

theorem rkPositiveValue_bound (f : Z→L[ℝ] ℝ) {x : Z} (hx : 0≤x) :
    ∀ y ∈ f '' Icc 0 x,y≤‖f‖*‖x‖ := by
  rintro _ ⟨y,hy,rfl⟩
  refine (le_abs_self _).trans ?_
  rw [← Real.norm_eq_abs]
  exact (f.le_opNorm y).trans (mul_le_mul_of_nonneg_left (norm_le_norm_of_abs_le_abs
    (by rw [abs_of_nonneg hy.1,abs_of_nonneg hx]; exact hy.2)) (norm_nonneg _))

theorem rkPositiveValue_bdd (f : Z→L[ℝ] ℝ) {x : Z} (hx : 0≤x) :
    BddAbove (f '' Icc 0 x) :=
  ⟨‖f‖*‖x‖,rkPositiveValue_bound f hx⟩

omit [IsOrderedAddMonoid Z] [HasSolidNorm Z] in
theorem rkPositiveValue_le_of_bound (f : Z→L[ℝ] ℝ) {x : Z} (hx : 0≤x)
    {c : ℝ} (hc : ∀ ⦃y : Z⦄, y ∈ Icc 0 x → f y≤c) : rkPositiveValue f x≤c := by
  unfold rkPositiveValue
  apply csSup_le ((show (Icc (0:Z) x).Nonempty from ⟨0,le_rfl,hx⟩).image f)
  rintro _ ⟨y,hy,rfl⟩
  exact hc hy

theorem le_rkPositiveValue (f : Z→L[ℝ] ℝ) {x y : Z} (hy : y∈Icc 0 x) :
    f y≤rkPositiveValue f x :=
  le_csSup (rkPositiveValue_bdd f (hy.1.trans hy.2)) ⟨y,hy,rfl⟩

theorem rkPositiveValue_nonneg (f : Z→L[ℝ] ℝ) {x : Z} (hx : 0≤x) :
    0≤rkPositiveValue f x := by
  simpa only [map_zero] using le_rkPositiveValue f (y:=0) ⟨le_rfl,hx⟩

@[simp] theorem rkPositiveValue_zero (f : Z→L[ℝ] ℝ) : rkPositiveValue f 0=0 := by
  refine le_antisymm (rkPositiveValue_le_of_bound f le_rfl ?_) (rkPositiveValue_nonneg f le_rfl)
  intro y hy
  rw [show y=0 from le_antisymm hy.2 hy.1,map_zero]

omit [NormedSpace ℝ Z] [HasSolidNorm Z] in
theorem rk_interval_decompose {x y z : Z} (hx : 0≤x) (hy : 0≤y)
    (hz : z∈Icc 0 (x+y)) :
    ∃ a∈Icc 0 x,∃ b∈Icc 0 y,a+b=z := by
  let a := z⊓x
  let b := z-a
  refine ⟨a,⟨le_inf hz.1 hx,inf_le_right⟩,b,⟨sub_nonneg.mpr inf_le_left,?_⟩,?_⟩
  · change z-(z⊓x)≤y
    rw [sub_inf,sub_self]
    exact sup_le hy (sub_le_iff_le_add.mpr (by simpa only [add_comm] using hz.2))
  · simp [b]

theorem rkPositiveValue_add (f : Z→L[ℝ] ℝ) {x y : Z} (hx : 0≤x) (hy : 0≤y) :
    rkPositiveValue f (x+y)=rkPositiveValue f x+rkPositiveValue f y := by
  apply le_antisymm
  · apply rkPositiveValue_le_of_bound f (add_nonneg hx hy)
    intro z hz
    obtain ⟨a,ha,b,hb,rfl⟩ := rk_interval_decompose hx hy hz
    exact (map_add f a b).le.trans (add_le_add (le_rkPositiveValue f ha) (le_rkPositiveValue f hb))
  · have h (a : Z) (ha : a∈Icc 0 x) : rkPositiveValue f y≤rkPositiveValue f (x+y)-f a := by
      apply rkPositiveValue_le_of_bound f hy
      intro b hb
      have hab : f (a+b)≤rkPositiveValue f (x+y) :=
        le_rkPositiveValue f ⟨add_nonneg ha.1 hb.1,add_le_add ha.2 hb.2⟩
      rw [map_add] at hab
      linarith only [hab]
    have hc : rkPositiveValue f x≤rkPositiveValue f (x+y)-rkPositiveValue f y := by
      apply rkPositiveValue_le_of_bound f hx
      intro a ha
      linarith only [h a ha]
    linarith only [hc]

/-- Additive extension of a cone-additive reading. It realizes exactly the
same value on any difference of two nonnegative vectors. -/
def rkPositiveExtend (f : Z→L[ℝ] ℝ) (x : Z) : ℝ :=
  rkPositiveValue f x⁺-rkPositiveValue f x⁻

theorem rkPositiveExtend_sub (f : Z→L[ℝ] ℝ) {a b : Z} (ha : 0≤a) (hb : 0≤b) :
    rkPositiveExtend f (a-b)=rkPositiveValue f a-rkPositiveValue f b := by
  have he : (a-b)⁺+b=a+(a-b)⁻ :=
    sub_eq_sub_iff_add_eq_add.mp (posPart_sub_negPart (a-b))
  have h : rkPositiveValue f ((a-b)⁺+b)=rkPositiveValue f (a+(a-b)⁻) := congrArg _ he
  rw [rkPositiveValue_add f (posPart_nonneg _) hb,rkPositiveValue_add f ha (negPart_nonneg _)] at h
  unfold rkPositiveExtend
  linarith only [h]

theorem rkPositiveExtend_of_nonneg (f : Z→L[ℝ] ℝ) {x : Z} (hx : 0≤x) :
    rkPositiveExtend f x=rkPositiveValue f x := by
  simpa only [sub_zero,rkPositiveValue_zero] using rkPositiveExtend_sub f hx (b:=0) le_rfl

theorem rkPositiveExtend_add (f : Z→L[ℝ] ℝ) (x y : Z) :
    rkPositiveExtend f (x+y)=rkPositiveExtend f x+rkPositiveExtend f y := by
  have eq : x+y=(x⁺+y⁺)-(x⁻+y⁻) := by
    rw [add_sub_add_comm,posPart_sub_negPart,posPart_sub_negPart]
  rw [eq,rkPositiveExtend_sub f (add_nonneg (posPart_nonneg _) (posPart_nonneg _))
    (add_nonneg (negPart_nonneg _) (negPart_nonneg _)),
    rkPositiveValue_add f (posPart_nonneg _) (posPart_nonneg _),
    rkPositiveValue_add f (negPart_nonneg _) (negPart_nonneg _)]
  unfold rkPositiveExtend
  linarith

theorem rkPositiveExtend_norm (f : Z→L[ℝ] ℝ) (x : Z) :
    ‖rkPositiveExtend f x‖≤‖f‖*‖x‖ := by
  have A (w : Z) (hw : 0≤w) (h : w≤|x|) : rkPositiveValue f w≤‖f‖*‖x‖ := by
    refine (rkPositiveValue_le_of_bound f hw (fun {_} hy=>
      rkPositiveValue_bound f hw _ (mem_image_of_mem f hy))).trans ?_
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    rw [← norm_abs_eq_norm x]
    apply norm_le_norm_of_abs_le_abs
    simpa only [abs_of_nonneg hw,abs_abs] using h
  have hp : x⁺≤|x| := sup_le (le_abs_self _) (abs_nonneg _)
  have hn : x⁻≤|x| := sup_le (neg_le_abs _) (abs_nonneg _)
  rw [Real.norm_eq_abs,abs_le]
  unfold rkPositiveExtend
  constructor
  · linarith only [rkPositiveValue_nonneg f (posPart_nonneg x),A _ (negPart_nonneg x) hn]
  · linarith only [rkPositiveValue_nonneg f (negPart_nonneg x),A _ (posPart_nonneg x) hp]

def rkPositiveHom (f : Z→L[ℝ] ℝ) : Z→+ℝ where
  toFun := rkPositiveExtend f
  map_zero' := by rw [rkPositiveExtend_of_nonneg f le_rfl,rkPositiveValue_zero]
  map_add' := rkPositiveExtend_add f

/-- The positive part is an actual continuous linear functional, not merely
a collection of independently specified values on the cone. -/
def rkPositivePart (f : Z→L[ℝ] ℝ) : Z→L[ℝ] ℝ :=
  (rkPositiveHom f).toRealLinearMap (by
    apply (AddMonoidHomClass.lipschitz_of_bound (rkPositiveHom f) ‖f‖
      (fun x=>by exact rkPositiveExtend_norm f x)).continuous)

theorem rkPositivePart_apply (f : Z→L[ℝ] ℝ) {x : Z} (hx : 0≤x) :
    rkPositivePart f x = sSup (f '' Icc 0 x) :=
  rkPositiveExtend_of_nonneg f hx

#print axioms rkPositivePart_apply
end InvariantsAndUniversality.MeasureGeometry.RieszKantorovich
end


noncomputable section
open Set
namespace InvariantsAndUniversality.MeasureGeometry.RieszKantorovich

variable {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [Lattice Z] [IsOrderedAddMonoid Z] [HasSolidNorm Z]

/-- The Banach lattice dual order, tested on the predual positive cone.
This is independent of the choice of topology on the dual. -/
def rkDualLe (f g : StrongDual ℝ Z) : Prop :=
  ∀ ⦃x : Z⦄,0≤x→f x≤g x

omit [HasSolidNorm Z] in
theorem rkDualLe_antisymm {f g : StrongDual ℝ Z} (h : rkDualLe f g) (h' : rkDualLe g f) :
    f=g := by
  ext x
  have eq (x' : Z) (hx' : 0≤x') : f x' = g x' := le_antisymm (h hx') (h' hx')
  have e : x=x⁺-x⁻ := (posPart_sub_negPart x).symm
  conv_lhs => rw [e,map_sub,eq _ (posPart_nonneg _),eq _ (negPart_nonneg _)]
  exact (map_sub g _ _).symm.trans (congrArg g e.symm)

omit [HasSolidNorm Z] in
omit [IsOrderedAddMonoid Z] in
theorem rkDualLe_neg_iff {f g : StrongDual ℝ Z} : rkDualLe (-f) (-g) ↔ rkDualLe g f := by
  unfold rkDualLe
  simp only [neg_apply,neg_le_neg_iff]

/-- Exposed scope keeps the dual cone order opt-in, rather than changing
any existing pointwise orders on mappings elsewhere. -/
scoped instance rkDualPartialOrder : PartialOrder (StrongDual ℝ Z) where
  le := rkDualLe
  le_refl := fun _ _ _=>le_rfl
  le_trans := fun _ _ _ hab hbc _ hx=>(hab hx).trans (hbc hx)
  le_antisymm := fun _ _=>rkDualLe_antisymm

def rkSup (f g : StrongDual ℝ Z) : StrongDual ℝ Z :=
  g+rkPositivePart (f-g)

def rkInf (f g : StrongDual ℝ Z) : StrongDual ℝ Z :=
  -rkSup (-f) (-g)

theorem rkSup_apply (f g : StrongDual ℝ Z) {x : Z} (hx : 0≤x) :
    rkSup f g x = g x + sSup ((f-g) '' Icc 0 x) := by
  rw [rkSup,add_apply,rkPositivePart_apply _ hx]

theorem rkDualLe_sup_left (f g : StrongDual ℝ Z) : rkDualLe f (rkSup f g) := by
  intro x hx
  have h := le_rkPositiveValue (f-g) (x:=x) (y:=x) ⟨hx,le_rfl⟩
  rw [rkSup_apply _ _ hx]
  change (f-g) x≤sSup ((f-g) '' Icc 0 x) at h
  rw [sub_apply] at h
  linarith only [h]

theorem rkDualLe_sup_right (f g : StrongDual ℝ Z) : rkDualLe g (rkSup f g) := by
  intro x hx
  rw [rkSup_apply _ _ hx]
  exact le_add_of_nonneg_right (rkPositiveValue_nonneg (f-g) hx)

theorem rkDualLe_sup_le {f g h : StrongDual ℝ Z} (hf : rkDualLe f h) (hg : rkDualLe g h) :
    rkDualLe (rkSup f g) h := by
  intro x hx
  rw [rkSup_apply _ _ hx]
  have hm : rkPositiveValue (f-g) x≤h x-g x := by
    apply rkPositiveValue_le_of_bound (f-g) hx
    intro y hy
    have hf' := hf hy.1
    have hg' := hg (sub_nonneg.mpr hy.2)
    rw [map_sub,map_sub] at hg'
    rw [sub_apply]
    linarith only [hf',hg']
  change sSup ((f-g) '' Icc 0 x)≤h x-g x at hm
  linarith only [hm]

theorem rkDualLe_inf_left (f g : StrongDual ℝ Z) : rkDualLe (rkInf f g) f := by
  rw [rkInf,← neg_neg f,rkDualLe_neg_iff,neg_neg]
  exact rkDualLe_sup_left (-f) (-g)

theorem rkDualLe_inf_right (f g : StrongDual ℝ Z) : rkDualLe (rkInf f g) g := by
  rw [rkInf,← neg_neg g,rkDualLe_neg_iff,neg_neg]
  exact rkDualLe_sup_right (-f) (-g)

theorem rkDualLe_le_inf {f g h : StrongDual ℝ Z} (hf : rkDualLe h f) (hg : rkDualLe h g) :
    rkDualLe h (rkInf f g) := by
  rw [rkInf,← neg_neg h,rkDualLe_neg_iff]
  exact rkDualLe_sup_le (rkDualLe_neg_iff.2 hf) (rkDualLe_neg_iff.2 hg)

scoped instance rkDualLattice : Lattice (StrongDual ℝ Z) where
  sup := rkSup
  le_sup_left := rkDualLe_sup_left
  le_sup_right := rkDualLe_sup_right
  sup_le := fun _ _ _=>rkDualLe_sup_le
  inf := rkInf
  inf_le_left := rkDualLe_inf_left
  inf_le_right := rkDualLe_inf_right
  le_inf := fun _ _ _=>rkDualLe_le_inf
  __ := rkDualPartialOrder

scoped instance rkDualOrderedAdd : IsOrderedAddMonoid (StrongDual ℝ Z) where
  add_le_add_left f g h k := by
    intro x hx
    exact add_le_add_left (h hx) (k x)

omit [HasSolidNorm Z] in
@[simp] theorem rkDual_le_iff {f g : StrongDual ℝ Z} : f≤g ↔ ∀ ⦃x⦄,0≤x→f x≤g x := Iff.rfl

theorem rkDual_positivePart_eq (f : StrongDual ℝ Z) : f⁺=rkPositivePart f := by
  change rkSup f 0 = rkPositivePart f
  simp [rkSup]

/-- Classical Riesz–Kantorovich formula for the lattice supremum as
an actual member of the given real continuous dual. -/
theorem printed_dual_riesz_kantorovich_sup (f g : StrongDual ℝ Z) {x : Z} (hx : 0≤x) :
    (f⊔g) x = sSup ((fun y=>f y+g (x-y)) '' Icc 0 x) := by
  change rkSup f g x = _
  rw [rkSup_apply _ _ hx]
  have eq : ((fun y=>f y+g (x-y)) '' Icc 0 x) =
      (fun r=>g x+r) '' ((f-g) '' Icc 0 x) := by
    rw [image_image]
    congr 1
    funext y
    simp only [map_sub,sub_apply]
    linarith
  rw [eq]
  have U := isLUB_csSup ((show (Icc (0:Z) x).Nonempty from ⟨0,le_rfl,hx⟩).image (f-g))
    (rkPositiveValue_bdd (f-g) hx)
  have V : IsLUB ((fun r=>g x+r) '' ((f-g) '' Icc 0 x))
      (g x+sSup ((f-g) '' Icc 0 x)) := by
    apply (OrderIso.addLeft (g x)).isLUB_image.mpr
    simpa using U
  exact (V.csSup_eq (((show (Icc (0:Z) x).Nonempty from ⟨0,le_rfl,hx⟩).image (f-g)).image _)).symm

#print axioms printed_dual_riesz_kantorovich_sup
end InvariantsAndUniversality.MeasureGeometry.RieszKantorovich
end


noncomputable section
open Set
namespace InvariantsAndUniversality.MeasureGeometry.RieszKantorovich
open scoped InvariantsAndUniversality.MeasureGeometry.RieszKantorovich

variable {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [Lattice Z] [IsOrderedAddMonoid Z] [HasSolidNorm Z]

omit [NormedSpace ℝ Z] [HasSolidNorm Z] in
theorem rk_q_abs_le {x y : Z} (h : y ∈ Icc 0 x) :
    |y-(x-y)|≤x := by
  have he : y-(x-y)=(y+y)-x := by abel
  rw [he]
  change (y+y-x)⊔(-(y+y-x))≤x
  apply sup_le
  · rw [sub_le_iff_le_add]
    exact add_le_add h.2 h.2
  · apply neg_le.mpr
    rw [le_sub_iff_add_le,neg_add_cancel]
    exact add_nonneg h.1 h.1

/-- The literal dual modulus formula on the positive predual cone. -/
theorem printed_dual_riesz_kantorovich_abs [PosSMulMono ℝ Z]
    (f : StrongDual ℝ Z) {x : Z} (hx : 0≤x) :
    |f| x = sSup (f '' {y : Z | |y|≤x}) := by
  rw [abs,printed_dual_riesz_kantorovich_sup f (-f) hx]
  congr 1
  ext r
  constructor
  · rintro ⟨y,hy,rfl⟩
    refine ⟨y-(x-y),rk_q_abs_le hy,?_⟩
    change f (y-(x-y))=f y+(-f) (x-y)
    rw [map_sub,neg_apply,sub_eq_add_neg]
  · rintro ⟨y,hy,rfl⟩
    have hp : -x≤y ∧ y≤x :=
      ⟨neg_le.mp (le_sup_right.trans (show y⊔(-y)≤x from hy)),
        le_sup_left.trans (show y⊔(-y)≤x from hy)⟩
    let a : Z := (1/2:ℝ) • (x+y)
    have ha (u : Z) : (1/2:ℝ) • (u+u)=u := by
      rw [← two_smul ℝ u,smul_smul]
      norm_num
    have h0 : 0≤a := smul_nonneg (by norm_num) (by
      simpa only [add_neg_cancel] using add_le_add_right hp.1 x)
    have h1 : a≤x := (smul_le_smul_of_nonneg_left (add_le_add_right hp.2 x)
      (by norm_num : 0≤(1/2:ℝ))).trans_eq (ha x)
    have hh : a+a=x+y := by
      rw [← two_smul ℝ a]
      dsimp only [a]
      rw [smul_smul]
      norm_num
    refine ⟨a,⟨h0,h1⟩,?_⟩
    have hEq : a-(x-a)=y := by calc
      _ = (a+a)-x := by abel
      _ = y := by rw [hh]; abel
    change f a+(-f) (x-a)=f y
    calc
      f a+(-f) (x-a) = f (a-(x-a)) := by
        rw [neg_apply]
        exact (sub_eq_add_neg (f a) (f (x-a))).symm.trans (map_sub f a (x-a)).symm
      _ = f y := congrArg f hEq

theorem rkDual_abs_eval (f : StrongDual ℝ Z) {x : Z} (hx : 0≤x) :
    |f x| ≤ |f| x := by
  rw [abs_le]
  have h₁ : f≤|f| := le_abs_self _
  have h₂ : -f≤|f| := neg_le_abs _
  refine ⟨?_,h₁ hx⟩
  rw [neg_le]
  simpa only [neg_apply] using h₂ hx

theorem rkDual_abs_eval_all (f : StrongDual ℝ Z) (x : Z) :
    |f x| ≤ |f| |x| := by
  have h : x = x⁺-x⁻ := (posPart_sub_negPart x).symm
  have h' : x⁺+x⁻=|x| := posPart_add_negPart x
  calc
    |f x| = |f x⁺-f x⁻| := congrArg abs ((congrArg f h).trans (map_sub f _ _))
    _ ≤ |f x⁺|+|f x⁻| := by simpa only [sub_zero,zero_sub,abs_neg] using abs_sub_le (f x⁺) 0 (f x⁻)
    _ ≤ |f| x⁺+|f| x⁻ := add_le_add (rkDual_abs_eval f (posPart_nonneg _))
      (rkDual_abs_eval f (negPart_nonneg _))
    _ = |f| |x| := by rw [← map_add,h']

theorem rkDual_abs_eval_le (f : StrongDual ℝ Z) {x : Z} (hx : 0≤x) :
    |f| x≤‖f‖*‖x‖ := by
  rw [abs,printed_dual_riesz_kantorovich_sup f (-f) hx]
  apply csSup_le
  · exact ⟨f 0+(-f) (x-0),⟨0,⟨le_rfl,hx⟩,rfl⟩⟩
  · rintro _ ⟨y,hy,rfl⟩
    have hX : ‖y-(x-y)‖≤‖x‖ := norm_le_norm_of_abs_le_abs (by
      rw [abs_of_nonneg hx]; exact rk_q_abs_le hy)
    change f y+(-f) (x-y)≤‖f‖*‖x‖
    rw [neg_apply,← sub_eq_add_neg,← map_sub]
    exact (le_abs_self _).trans ((Real.norm_eq_abs _).symm ▸ f.le_opNorm_of_le hX)

theorem rkDual_norm_abs (f : StrongDual ℝ Z) : ‖|f|‖=‖f‖ := by
  apply le_antisymm
  · apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg f)
    intro x
    rw [Real.norm_eq_abs]
    have hpos : (0 : StrongDual ℝ Z)≤|f| := abs_nonneg _
    have h1 : |(|f|) x| ≤ (|f|) |x| := by
      simpa only [abs_of_nonneg hpos] using rkDual_abs_eval_all |f| x
    exact h1.trans ((rkDual_abs_eval_le f (abs_nonneg x)).trans_eq
      (congrArg (fun r=>‖f‖*r) (norm_abs_eq_norm x)))
  · apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg |f|)
    intro x
    rw [Real.norm_eq_abs]
    exact (rkDual_abs_eval_all f x).trans ((le_abs_self _).trans
      ((Real.norm_eq_abs _).symm ▸ (|f|).le_opNorm_of_le (norm_abs_eq_norm x).le))

scoped instance rkDualHasSolidNorm : HasSolidNorm (StrongDual ℝ Z) where
  solid {f g} h := by
    apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg g)
    intro x
    rw [Real.norm_eq_abs]
    refine (rkDual_abs_eval_all f x).trans ((h (abs_nonneg x)).trans ?_)
    calc
      |g| |x| ≤ ‖|g|‖*‖|x|‖ := (le_abs_self _).trans ((Real.norm_eq_abs _).symm ▸ (|g|).le_opNorm _)
      _ = ‖g‖*‖x‖ := by rw [rkDual_norm_abs,norm_abs_eq_norm]


theorem printed_dual_riesz_kantorovich_inf (f g : StrongDual ℝ Z) {x : Z} (hx : 0≤x) :
    (f⊓g) x = sInf ((fun y=>f y+g (x-y)) '' Icc 0 x) := by
  let S := (fun y=>f y+g (x-y)) '' Icc 0 x
  change (-rkSup (-f) (-g)) x = sInf S
  rw [neg_apply, show rkSup (-f) (-g) x = ((-f)⊔(-g)) x from rfl,
    printed_dual_riesz_kantorovich_sup (-f) (-g) hx]
  have he : ((fun y=>(-f) y+(-g) (x-y)) '' Icc 0 x)=(fun r : ℝ=>-r) '' S := by
    rw [show S=_ from rfl,image_image]
    congr 1
    funext y
    simp only [neg_apply,neg_add_rev,add_comm]
  rw [he]
  have hS : S.Nonempty := (show (Icc (0:Z) x).Nonempty from ⟨0,le_rfl,hx⟩).image _
  have hB : BddBelow S := by
    refine ⟨-(‖f‖*‖x‖+‖g‖*‖x‖),?_⟩
    rintro _ ⟨y,hy,rfl⟩
    have hy' : x-y∈Icc 0 x := ⟨sub_nonneg.mpr hy.2,sub_le_self x hy.1⟩
    have hf := rkPositiveValue_bound (-f) hx _ (mem_image_of_mem (-f) hy)
    have hg := rkPositiveValue_bound (-g) hx _ (mem_image_of_mem (-g) hy')
    simp only [neg_apply,norm_neg] at hf hg
    linarith only [hf,hg]
  have hT : IsLUB ((fun r : ℝ=>-r) '' S) (-sInf S) := by
    refine ⟨?_,?_⟩
    · rintro _ ⟨r,hr,rfl⟩
      exact neg_le_neg (csInf_le hB hr)
    · intro r hr
      apply neg_le.mpr
      apply le_csInf hS
      intro t ht
      exact (neg_le.mp (hr (mem_image_of_mem (fun r : ℝ=>-r) ht)))
  rw [hT.csSup_eq (hS.image _),neg_neg]

#print axioms printed_dual_riesz_kantorovich_inf
#print axioms printed_dual_riesz_kantorovich_abs
#print axioms rkDual_norm_abs
end InvariantsAndUniversality.MeasureGeometry.RieszKantorovich
end


noncomputable section
open Set
namespace InvariantsAndUniversality.MeasureGeometry.RieszKantorovich
open scoped InvariantsAndUniversality.MeasureGeometry.RieszKantorovich
variable {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [Lattice Z] [IsOrderedAddMonoid Z] [HasSolidNorm Z]

/-- Extend a positive, cone-additive, linearly bounded reading to the
actual continuous real dual. -/
def rkConeHom (u : Z→ℝ) (h0 : u 0=0)
    (hadd : ∀ ⦃x y⦄,0≤x→0≤y→u (x+y)=u x+u y) : Z→+ℝ := by
  let F (x : Z) := u x⁺ - u x⁻
  have sub (a b : Z) (ha : 0≤a) (hb : 0≤b) : F (a-b)=u a-u b := by
    have he : (a-b)⁺+b=a+(a-b)⁻ :=
      sub_eq_sub_iff_add_eq_add.mp (posPart_sub_negPart (a-b))
    have h := congrArg u he
    rw [hadd (posPart_nonneg _) hb,hadd ha (negPart_nonneg _)] at h
    unfold F
    linarith only [h]
  refine ⟨⟨F,by simp [F,h0]⟩,fun x y=>?_⟩
  have he : x+y=(x⁺+y⁺)-(x⁻+y⁻) := by
    rw [add_sub_add_comm,posPart_sub_negPart,posPart_sub_negPart]
  change F (x+y)=F x+F y
  rw [he,sub _ _ (add_nonneg (posPart_nonneg _) (posPart_nonneg _))
    (add_nonneg (negPart_nonneg _) (negPart_nonneg _)),
    hadd (posPart_nonneg _) (posPart_nonneg _),
    hadd (negPart_nonneg _) (negPart_nonneg _)]
  unfold F
  linarith

def rkConeDual (u : Z→ℝ) (h0 : u 0=0)
    (hadd : ∀ ⦃x y⦄,0≤x→0≤y→u (x+y)=u x+u y)
    (C : ℝ) (hu : ∀ ⦃x⦄,0≤x→0≤u x ∧ u x≤C*‖x‖)
    (hc : 0≤C) : StrongDual ℝ Z := by
  refine (rkConeHom u h0 hadd).toRealLinearMap
    ((AddMonoidHomClass.lipschitz_of_bound (rkConeHom u h0 hadd) C (fun x=>?_)).continuous)
  change ‖u x⁺ - u x⁻‖≤C*‖x‖
  rw [Real.norm_eq_abs,abs_le]
  have mono (w : Z) (hw : 0≤w) (h : w≤|x|) : u w≤C*‖x‖ := by
    refine (hu hw).2.trans (mul_le_mul_of_nonneg_left ?_ hc)
    rw [← norm_abs_eq_norm x]
    exact norm_le_norm_of_abs_le_abs (by simpa only [abs_of_nonneg hw,abs_abs] using h)
  have hp := mono _ (posPart_nonneg x) (sup_le (le_abs_self _) (abs_nonneg _))
  have hn := mono _ (negPart_nonneg x) (sup_le (neg_le_abs _) (abs_nonneg _))
  constructor
  · linarith only [hn,(hu (posPart_nonneg x)).1]
  · linarith only [hp,(hu (negPart_nonneg x)).1]

theorem rkConeDual_apply (u : Z→ℝ) (h0 : u 0=0)
    (hadd : ∀ ⦃x y⦄,0≤x→0≤y→u (x+y)=u x+u y)
    (C : ℝ) (hu : ∀ ⦃x⦄,0≤x→0≤u x ∧ u x≤C*‖x‖)
    (hc : 0≤C) {x : Z} (hx : 0≤x) : rkConeDual u h0 hadd C hu hc x=u x := by
  change u x⁺-u x⁻=u x
  rw [posPart_eq_self.2 hx,negPart_eq_zero.2 hx,h0,sub_zero]

/-- Evaluation cut of the printed proof, prior to extension off the cone. -/
def rkLocalCone (f : StrongDual ℝ Z) (a x : Z) : ℝ :=
  sSup (range fun n : ℕ=>f (x⊓n • a))

omit [HasSolidNorm Z] in
theorem rkLocalCone_bounds (f : StrongDual ℝ Z) (hf : 0≤f)
    {a x : Z} (_ha : 0≤a) (hx : 0≤x) :
    (∀ n : ℕ, f (x⊓n • a)≤rkLocalCone f a x) ∧
      0≤rkLocalCone f a x ∧ rkLocalCone f a x≤f x := by
  have he (n : ℕ) : f (x⊓n • a)≤f x := by
    have H := (rkDual_le_iff.mp hf) (sub_nonneg.mpr (inf_le_left (a:=x) (b:=n • a)))
    simpa only [zero_apply,map_sub,sub_zero,sub_nonneg] using H
  have hb : BddAbove (range fun n : ℕ=>f (x⊓n • a)) := by
    refine ⟨f x,?_⟩
    rintro _ ⟨n,rfl⟩
    exact he n
  have hm (n : ℕ) : f (x⊓n • a)≤rkLocalCone f a x := le_csSup hb (mem_range_self n)
  refine ⟨hm,?_,csSup_le (range_nonempty _) ?_⟩
  · simpa only [zero_nsmul,inf_eq_right.mpr hx,map_zero] using hm 0
  · rintro _ ⟨n,rfl⟩
    exact he n

omit [HasSolidNorm Z] in
theorem rkLocalCone_zero (f : StrongDual ℝ Z) {a : Z} (ha : 0≤a) :
    rkLocalCone f a 0=0 := by
  unfold rkLocalCone
  simp only [inf_eq_left.mpr (nsmul_nonneg ha _),map_zero,
    range_const, csSup_singleton]

omit [HasSolidNorm Z] in
theorem rkLocalCone_add (f : StrongDual ℝ Z) (hf : 0≤f)
    {a x y : Z} (ha : 0≤a) (hx : 0≤x) (hy : 0≤y) :
    rkLocalCone f a (x+y)=rkLocalCone f a x+rkLocalCone f a y := by
  have mono : Monotone f := fun u v h=>by
    have H := (rkDual_le_iff.mp hf) (sub_nonneg.mpr h)
    simpa only [zero_apply,map_sub,sub_zero,sub_nonneg] using H
  obtain ⟨bx,-⟩ := rkLocalCone_bounds f hf ha hx
  obtain ⟨byY,-⟩ := rkLocalCone_bounds f hf ha hy
  obtain ⟨bxy,-⟩ := rkLocalCone_bounds f hf ha (add_nonneg hx hy)
  apply le_antisymm
  · apply csSup_le (range_nonempty _)
    rintro _ ⟨n,rfl⟩
    let z := (x+y)⊓n • a
    obtain ⟨l,hl,m,hm,he⟩ := rk_interval_decompose hx hy
      (z:=z) ⟨le_inf (add_nonneg hx hy) (nsmul_nonneg ha n),inf_le_left⟩
    have hla : l≤n • a := (le_add_of_nonneg_right hm.1).trans (he ▸ inf_le_right)
    have hma : m≤n • a := (le_add_of_nonneg_left hl.1).trans (he ▸ inf_le_right)
    change f z≤_
    rw [← he,map_add]
    exact add_le_add ((mono (le_inf hl.2 hla)).trans (bx n)) ((mono (le_inf hm.2 hma)).trans (byY n))
  · have H (n : ℕ) : rkLocalCone f a y≤rkLocalCone f a (x+y)-f (x⊓n • a) := by
      apply csSup_le (range_nonempty _)
      rintro _ ⟨m,rfl⟩
      have h : (x⊓n • a)+(y⊓m • a)≤(x+y)⊓(n+m) • a := by
        refine le_inf (add_le_add inf_le_left inf_le_left) ?_
        rw [add_nsmul]
        exact add_le_add inf_le_right inf_le_right
      have ht := (mono h).trans (bxy (n+m))
      rw [map_add] at ht
      linarith only [ht]
    have H' : rkLocalCone f a x≤rkLocalCone f a (x+y)-rkLocalCone f a y := by
      apply csSup_le (range_nonempty _)
      rintro _ ⟨n,rfl⟩
      linarith only [H n]
    linarith only [H']

def rkLocalize (f : StrongDual ℝ Z) (hf : 0≤f) (a : Z) (ha : 0≤a) : StrongDual ℝ Z :=
  rkConeDual (rkLocalCone f a) (rkLocalCone_zero f ha) (fun {_ _} hx hy=>rkLocalCone_add f hf ha hx hy)
    ‖f‖ (fun x hx=>⟨(rkLocalCone_bounds f hf ha hx).2.1,
      (rkLocalCone_bounds f hf ha hx).2.2.trans ((le_abs_self _).trans
        ((Real.norm_eq_abs _).symm ▸ f.le_opNorm x))⟩) (norm_nonneg f)

theorem rkLocalize_apply (f : StrongDual ℝ Z) (hf : 0≤f) (a : Z) (ha : 0≤a)
    {x : Z} (hx : 0≤x) : rkLocalize f hf a ha x=rkLocalCone f a x :=
  rkConeDual_apply _ _ _ _ _ _ hx

theorem rkLocalize_positive (f : StrongDual ℝ Z) (hf : 0≤f) (a : Z) (ha : 0≤a) :
    0≤rkLocalize f hf a ha ∧ rkLocalize f hf a ha≤f := by
  constructor <;> intro x hx <;> rw [rkLocalize_apply _ _ _ _ hx]
  · simpa only [zero_apply] using (rkLocalCone_bounds f hf ha hx).2.1
  · exact (rkLocalCone_bounds f hf ha hx).2.2

theorem rkLocalize_exact_on_cut (f : StrongDual ℝ Z) (hf : 0≤f) (a : Z) (ha : 0≤a)
    {x : Z} (hx : 0≤x) (n : ℕ) (h : x≤n • a) : rkLocalize f hf a ha x=f x := by
  rw [rkLocalize_apply f hf a ha hx]
  exact (rkLocalCone_bounds f hf ha hx).2.2.antisymm (by
    simpa only [inf_eq_left.mpr h] using (rkLocalCone_bounds f hf ha hx).1 n)

omit [HasSolidNorm Z] in
theorem rkDual_positive_monotone {f : StrongDual ℝ Z} (hf : 0≤f) :
    Monotone f := by
  intro u v h
  have H := (rkDual_le_iff.mp hf) (sub_nonneg.mpr h)
  simpa only [zero_apply,map_sub,sub_zero,sub_nonneg] using H

/-- A positive functional annihilating the predual cut is disjoint from
the localized reading, with no order-continuity assumption. -/
theorem rkLocalize_inf_eq_zero_of_annihilate
    (f h : StrongDual ℝ Z) (hf : 0≤f) (hh : 0≤h) (a : Z) (ha : 0≤a) (hz : h a=0) :
    h⊓rkLocalize f hf a ha=0 := by
  let g := rkLocalize f hf a ha
  let v := h⊓g
  have hv : 0≤v := le_inf hh (rkLocalize_positive f hf a ha).1
  have hva : v a=0 := le_antisymm ((rkDual_le_iff.mp (inf_le_left (a:=h) (b:=g)) ha).trans_eq hz) (hv ha)
  have vcut (x : Z) (hx : 0≤x) (n : ℕ) : v (x⊓n • a)=0 := by
    refine le_antisymm ((rkDual_positive_monotone hv inf_le_right).trans_eq ?_)
      (hv (le_inf hx (nsmul_nonneg ha n)))
    rw [map_nsmul,hva,nsmul_zero]
  have hv0 (x : Z) (hx : 0≤x) : v x≤0 := by
    have hN (n : ℕ) : f (x⊓n • a)≤g x-v x := by
      have h := (rkDual_le_iff.mp (inf_le_right (a:=h) (b:=g)))
        (sub_nonneg.mpr (inf_le_left (a:=x) (b:=n • a)))
      rw [map_sub,map_sub,vcut x hx n,rkLocalize_exact_on_cut f hf a ha
        (le_inf hx (nsmul_nonneg ha n)) n inf_le_right] at h
      linarith only [h]
    have he : rkLocalCone f a x≤g x-v x := by
      refine csSup_le (range_nonempty _) ?_
      rintro _ ⟨n,rfl⟩
      exact hN n
    rw [← rkLocalize_apply f hf a ha hx] at he
    linarith only [he]
  exact le_antisymm (show rkDualLe v 0 from fun {x} hx=>by simpa only [zero_apply] using hv0 x hx) hv


omit [NormedSpace ℝ Z] [HasSolidNorm Z] in
theorem rk_predual_inf_nsmul_zero {x a : Z} (hx : 0≤x) (ha : 0≤a)
    (h : x⊓a=0) (n : ℕ) : x⊓n • a=0 := by
  induction n with
  | zero => rw [zero_nsmul,inf_eq_right.mpr hx]
  | succ n ih =>
    rw [succ_nsmul]
    let z := x⊓(n • a+a)
    have hz : 0≤z := le_inf hx (add_nonneg (nsmul_nonneg ha n) ha)
    obtain ⟨u,hu,v,hv,he⟩ := rk_interval_decompose (nsmul_nonneg ha n) ha
      (z:=z) ⟨hz,inf_le_right⟩
    have hux : u≤x := (le_add_of_nonneg_right hv.1).trans (he ▸ inf_le_left)
    have hvx : v≤x := (le_add_of_nonneg_left hu.1).trans (he ▸ inf_le_left)
    have hu0 : u=0 := (le_inf hux hu.2).trans_eq ih |>.antisymm hu.1
    have hv0 : v=0 := (le_inf hvx hv.2).trans_eq h |>.antisymm hv.1
    change z=0
    rw [← he,hu0,hv0,add_zero]

theorem rkLocalize_apply_of_predual_disjoint
    (f : StrongDual ℝ Z) (hf : 0≤f) {a x : Z} (ha : 0≤a) (hx : 0≤x) (h : x⊓a=0) :
    rkLocalize f hf a ha x=0 := by
  rw [rkLocalize_apply f hf a ha hx]
  simp only [rkLocalCone,rk_predual_inf_nsmul_zero hx ha h,map_zero,range_const,csSup_singleton]

#print axioms rkLocalize_inf_eq_zero_of_annihilate
#print axioms rkLocalize_apply_of_predual_disjoint
end InvariantsAndUniversality.MeasureGeometry.RieszKantorovich
end


noncomputable section
open Set Filter Topology
open scoped Topology
namespace InvariantsAndUniversality.MeasureGeometry.RieszKantorovich
variable {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [Lattice Z] [IsOrderedAddMonoid Z] [HasSolidNorm Z]

/-- Order continuity of the original norm. Down-directed families with
infimum zero are the range formulation of decreasing nets to zero. -/
def rkOrderContinuousNorm (Z : Type*) [NormedAddCommGroup Z] [Lattice Z] : Prop :=
  ∀ D : Set Z,D.Nonempty→DirectedOn (·≥·) D→IsGLB D 0→
    ∀ ε : ℝ,0<ε→∃ d∈D,‖d‖<ε

/-- The gaps between an upper bound and a member of an upward-directed
family decrease to zero in order. A positive common gap can repeatedly
be subtracted from any upper bound. -/
theorem rkDirectedUpperGaps {S : Set Z} (hS : S.Nonempty) (hD : DirectedOn (·≤·) S)
    (hb : BddAbove S) :
    let D := {d : Z | ∃ u∈upperBounds S,∃ s∈S,d=u-s}
    D.Nonempty ∧ DirectedOn (·≥·) D ∧ IsGLB D 0 := by
  let D := {d : Z | ∃ u∈upperBounds S,∃ s∈S,d=u-s}
  obtain ⟨s0,hs0⟩ := hS
  obtain ⟨u0,hu0⟩ := hb
  refine ⟨⟨u0-s0,u0,hu0,s0,hs0,rfl⟩,?_,?_,?_⟩
  · rintro _ ⟨u,hu,s,hs,rfl⟩ _ ⟨v,hv,t,ht,rfl⟩
    obtain ⟨r,hr,hsr,htr⟩ := hD s hs t ht
    have huv : u⊓v∈upperBounds S := fun _ hw=>le_inf (hu hw) (hv hw)
    refine ⟨u⊓v-r,⟨u⊓v,huv,r,hr,rfl⟩,?_⟩
    exact ⟨sub_le_sub inf_le_left hsr,sub_le_sub inf_le_right htr⟩
  · rintro _ ⟨u,hu,s,hs,rfl⟩
    exact sub_nonneg.mpr (hu hs)
  · intro l hl
    let w := l⊔0
    have hw : 0≤w := le_sup_right
    have H (u : Z) (hu : u∈upperBounds S) : u-w∈upperBounds S := by
      intro s hs
      have hh : w≤u-s := sup_le (hl ⟨u,hu,s,hs,rfl⟩) (sub_nonneg.mpr (hu hs))
      have hs' := le_sub_iff_add_le.mp hh
      exact le_sub_iff_add_le.mpr (by simpa only [add_comm] using hs')
    have hN (n : ℕ) : u0-n • w∈upperBounds S := by
      induction n with
      | zero => simpa only [zero_nsmul,sub_zero] using hu0
      | succ n ih =>
        rw [succ_nsmul,← sub_sub]
        exact H _ ih
    have hbound (n : ℕ) : ‖n • w‖≤‖u0-s0‖ := by
      have nn : 0≤n • w := nsmul_nonneg hw _
      have aa : n • w≤u0-s0 := by
        apply le_sub_iff_add_le.mpr
        simpa only [add_comm] using le_sub_iff_add_le.mp (hN n hs0)
      exact norm_le_norm_of_abs_le_abs (by
        rw [abs_of_nonneg nn,abs_of_nonneg (sub_nonneg.mpr (hu0 hs0))]
        exact aa)
    have hw0 : w=0 := by
      by_contra hn
      have hpos : 0<‖w‖ := norm_pos_iff.mpr hn
      obtain ⟨n,hn'⟩ := exists_nat_gt (‖u0-s0‖/‖w‖)
      have he := hbound n
      rw [← Nat.cast_smul_eq_nsmul ℝ, norm_smul, Real.norm_eq_abs,abs_of_nonneg (Nat.cast_nonneg n)] at he
      exact (not_lt_of_ge he) ((div_lt_iff₀ hpos).mp hn')
    exact (le_sup_left : l≤w).trans_eq hw0

/-- Norm-order continuity plus Banach completeness implies actual
Dedekind completeness for upward-directed nonempty bounded families,
and approximation of their supremum in norm by their own members. -/
theorem rkDirectedLUB_of_orderContinuousNorm [CompleteSpace Z]
    (hOC : rkOrderContinuousNorm Z) {S : Set Z} (hS : S.Nonempty)
    (hD : DirectedOn (·≤·) S) (hb : BddAbove S) :
    ∃ x,IsLUB S x ∧ x∈closure S := by
  let D := {d : Z | ∃ u∈upperBounds S,∃ s∈S,d=u-s}
  have hG : D.Nonempty ∧ DirectedOn (·≥·) D ∧ IsGLB D 0 := rkDirectedUpperGaps hS hD hb
  let e (n : ℕ) : ℝ := 1/((n:ℝ)+1)
  have ep (n : ℕ) : 0<e n := one_div_pos.mpr (by positivity)
  have et : Tendsto e atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have he (n : ℕ) : ∃ (u : Z) (s : Z), u∈upperBounds S ∧ s∈S ∧ ‖u-s‖<e n := by
    obtain ⟨d,⟨u,hu,s,hs,rfl⟩,hd⟩ := hOC D hG.1 hG.2.1 hG.2.2 (e n) (ep n)
    exact ⟨u,s,hu,hs,hd⟩
  choose u s hu hs hcut using he
  have hsC : CauchySeq s := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N,hN⟩ := eventually_atTop.1 (et (Iio_mem_nhds (show (0:ℝ)<ε/2 by positivity)))
    refine ⟨N,fun m hm n hn=>?_⟩
    have hB : |s m-s n|≤(u m-s m)+(u n-s n) := by
      change (s m-s n)⊔(-(s m-s n))≤_
      refine sup_le ?_ ?_
      · exact (sub_le_sub_right (hu n (hs m)) _).trans
          (le_add_of_nonneg_left (sub_nonneg.mpr (hu m (hs m))))
      · rw [neg_sub]
        exact (sub_le_sub_right (hu m (hs n)) _).trans
          (le_add_of_nonneg_right (sub_nonneg.mpr (hu n (hs n))))
    rw [dist_eq_norm]
    have hs' : ‖s m-s n‖≤‖(u m-s m)+(u n-s n)‖ :=
      norm_le_norm_of_abs_le_abs (by exact hB.trans (le_abs_self _))
    exact (hs'.trans (norm_add_le _ _)).trans_lt (by
      have h1 := (hcut m).trans (hN m hm)
      have h2 := (hcut n).trans (hN n hn)
      linarith only [h1,h2])
  obtain ⟨x,hx⟩ := cauchySeq_tendsto_of_complete hsC
  have hz : Tendsto (fun n=>‖u n-s n‖) atTop (𝓝 0) :=
    squeeze_zero (fun _=>norm_nonneg _) (fun n=>(hcut n).le) et
  have ht : Tendsto (fun n=>u n-s n) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr hz
  have hu' : Tendsto u atTop (𝓝 x) := by simpa only [sub_add_cancel,zero_add] using ht.add hx
  refine ⟨x,⟨?_,?_⟩,?_⟩
  · intro y hy
    exact ge_of_tendsto' hu' fun n=>hu n hy
  · intro y hy
    exact le_of_tendsto' hx fun n=>hy (hs n)
  · exact mem_closure_of_tendsto hx (Eventually.of_forall hs)

#print axioms rkDirectedLUB_of_orderContinuousNorm
end InvariantsAndUniversality.MeasureGeometry.RieszKantorovich
end


noncomputable section
open Set Filter Topology
open scoped Topology InvariantsAndUniversality.MeasureGeometry.RieszKantorovich
namespace InvariantsAndUniversality.MeasureGeometry.RieszKantorovich
variable {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [Lattice Z] [IsOrderedAddMonoid Z] [HasSolidNorm Z]

def rkTailJoin (b : ℕ→Z) (n : ℕ) : ℕ→Z
  | 0 => b n
  | k+1 => rkTailJoin b n k ⊔ b (n+(k+1))

omit [NormedAddCommGroup Z] [NormedSpace ℝ Z] [IsOrderedAddMonoid Z] [HasSolidNorm Z] in
theorem rkTailJoin_mono (b : ℕ→Z) (n : ℕ) : Monotone (rkTailJoin b n) :=
  monotone_nat_of_le_succ (fun _=>le_sup_left)

omit [NormedAddCommGroup Z] [NormedSpace ℝ Z] [IsOrderedAddMonoid Z] [HasSolidNorm Z] in
theorem rkTailJoin_self_le (b : ℕ→Z) (n k : ℕ) : b (n+k)≤rkTailJoin b n k := by
  cases k
  · exact le_rfl
  · exact le_sup_right

omit [NormedAddCommGroup Z] [NormedSpace ℝ Z] [IsOrderedAddMonoid Z] [HasSolidNorm Z] in
theorem rkTailJoin_le (b : ℕ→Z) (n : ℕ) {x : Z} (h : ∀ k,b (n+k)≤x) (k : ℕ) :
    rkTailJoin b n k≤x := by
  induction k with
  | zero => exact h 0
  | succ k ih => exact sup_le ih (h (k+1))

/-- Disjoint positive dual laws are separated on the actual positive
predual cone when the original Banach-lattice norm is order continuous.
The disjoint comparison is the genuine StrongDual infimum. -/
theorem rkDisjoint_dual_null_detector [CompleteSpace Z]
    (hOC : rkOrderContinuousNorm Z) (f τ : StrongDual ℝ Z) (hf : 0≤f) (hτ : 0≤τ)
    (hd : τ⊓f=0) {x : Z} (hx : 0≤x) :
    ∃ y∈Icc 0 x,τ y=0 ∧ f x≤f y := by
  let e (n : ℕ) : ℝ := (1/2:ℝ)^n
  have e0 (n : ℕ) : 0<e n-e (n+1) := by
    have hp : 0<e n := pow_pos (by norm_num) _
    rw [show e (n+1)=e n*(1/2:ℝ) from pow_succ _ _]
    linarith only [hp]
  have et (n : ℕ) : Tendsto (fun k=>e (n+k)) atTop (𝓝 0) := by
    have ht : Tendsto (fun k : ℕ=>(1/2:ℝ)^k) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    simpa only [e,pow_add,mul_zero] using (tendsto_const_nhds (x:=e n)).mul ht
  have mnτ := rkDual_positive_monotone hτ
  have mnf := rkDual_positive_monotone hf
  let S : Set ℝ := (fun y : Z=>τ y+f (x-y)) '' Icc 0 x
  have hs : sInf S=0 := by
    rw [← printed_dual_riesz_kantorovich_inf τ f hx,hd,zero_apply]
  have ex (n : ℕ) : ∃ y∈Icc 0 x,τ y+f (x-y)<e n-e (n+1) := by
    by_contra! H
    have hL : e n-e (n+1)≤sInf S := by
      apply le_csInf ((show (Icc (0:Z) x).Nonempty from ⟨0,le_rfl,hx⟩).image _)
      rintro _ ⟨y,hy,rfl⟩
      exact H y hy
    exact (not_le_of_gt (e0 n)) (hL.trans_eq hs)
  choose a ha he using ex
  have hτa (n : ℕ) : τ (a n)≤e n-e (n+1) := by
    have nn := (rkDual_le_iff.mp hf) (sub_nonneg.mpr (ha n).2)
    rw [zero_apply] at nn
    linarith only [nn,he n]
  have hfa (n : ℕ) : f x-(e n-e (n+1))≤f (a n) := by
    have nn := (rkDual_le_iff.mp hτ) (ha n).1
    rw [zero_apply] at nn
    have H := he n
    rw [map_sub] at H
    linarith only [nn,H]
  have hJoin (n : ℕ) : ∃ s,IsLUB (range (rkTailJoin a n)) s ∧ s∈closure (range (rkTailJoin a n)) := by
    refine rkDirectedLUB_of_orderContinuousNorm hOC (range_nonempty _) ?_ ?_
    · rintro _ ⟨j,rfl⟩ _ ⟨k,rfl⟩
      exact ⟨rkTailJoin a n (max j k),mem_range_self _,rkTailJoin_mono a n (le_max_left _ _),
        rkTailJoin_mono a n (le_max_right _ _)⟩
    · exact ⟨x,by rintro _ ⟨k,rfl⟩; exact rkTailJoin_le a n (fun j=>(ha _).2) k⟩
  choose s hs hsC using hJoin
  have hsl (n k : ℕ) : a (n+k)≤s n :=
    (rkTailJoin_self_le a n k).trans ((hs n).1 (mem_range_self k))
  have hsu (n : ℕ) : s n≤x := (hs n).2
    (by rintro _ ⟨k,rfl⟩; exact rkTailJoin_le a n (fun j=>(ha _).2) k)
  have hsn (n : ℕ) : 0≤s n := (ha (n+0)).1.trans (hsl n 0)
  have hsm : Antitone s := by
    apply antitone_nat_of_succ_le
    intro n
    apply (hs (n+1)).2
    rintro _ ⟨k,rfl⟩
    apply rkTailJoin_le
    intro j
    rw [show n+1+j=n+(j+1) by omega]
    exact hsl n (j+1)
  have fsmall (n k : ℕ) : τ (rkTailJoin a n k)≤e n-e (n+k+1) := by
    induction k with
    | zero => simpa only [Nat.add_zero,rkTailJoin] using hτa n
    | succ k ih =>
      have hp : 0≤rkTailJoin a n k := (ha (n+k)).1.trans (rkTailJoin_self_le a n k)
      have ha' := (ha (n+(k+1))).1
      have lm : rkTailJoin a n (k+1)≤rkTailJoin a n k+a (n+(k+1)) :=
        sup_le (le_add_of_nonneg_right ha') (le_add_of_nonneg_left hp)
      have hw := mnτ lm
      rw [map_add] at hw
      have hc := hτa (n+(k+1))
      simp only [← Nat.add_assoc] at hc hw ⊢
      linarith only [hw,hc,ih]
  have τs (n : ℕ) : τ (s n)≤e n := by
    have hcr : IsClosed {v : Z | τ v≤e n} := isClosed_le τ.continuous continuous_const
    have sub : range (rkTailJoin a n)⊆{v : Z | τ v≤e n} := by
      rintro _ ⟨k,rfl⟩
      exact (fsmall n k).trans (sub_le_self _ (pow_nonneg (by norm_num) _))
    exact hcr.closure_subset_iff.2 sub (hsC n)
  have fs (n : ℕ) : f x≤f (s n) := by
    have H (k : ℕ) : f x-e (n+k)≤f (s n) := by
      have h := (hfa (n+k)).trans (mnf (hsl n k))
      have he : 0≤e (n+k+1) := pow_nonneg (by norm_num) _
      linarith only [h,he]
    have ht : Tendsto (fun k=>f x-e (n+k)) atTop (𝓝 (f x)) := by
      simpa only [sub_zero] using (tendsto_const_nhds (x:=f x)).sub (et n)
    exact le_of_tendsto' ht H
  obtain ⟨t,ht,hT⟩ := rkDirectedLUB_of_orderContinuousNorm hOC
    (S:=range fun n=>-s n) (range_nonempty _)
    (by
      rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩
      exact ⟨_,mem_range_self (max i j),neg_le_neg (hsm (le_max_left _ _)),
        neg_le_neg (hsm (le_max_right _ _))⟩)
    ⟨0,by rintro _ ⟨n,rfl⟩; exact neg_nonpos.mpr (hsn n)⟩
  have tz : -t≤s 0 := neg_le.mp (ht.1 (mem_range_self 0))
  have tpos : 0≤-t := neg_nonneg.mpr (ht.2 (by rintro _ ⟨n,rfl⟩; exact neg_nonpos.mpr (hsn n)))
  have τt : τ (-t)≤0 := by
    apply ge_of_tendsto' (by simpa only [Nat.zero_add] using et 0)
    intro k
    exact (mnτ (neg_le.mp (ht.1 (mem_range_self k)))).trans (τs k)
  refine ⟨-t,⟨tpos,tz.trans (hsu 0)⟩,le_antisymm τt (hτ tpos),?_⟩
  have hc : IsClosed {z : Z | f x≤f (-z)} :=
    isClosed_le continuous_const (f.continuous.comp continuous_neg)
  have sub : (range fun n=>-s n)⊆{z : Z | f x≤f (-z)} := by
    rintro _ ⟨k,rfl⟩
    simpa only [mem_ofPred_eq,neg_neg] using fs k
  exact hc.closure_subset_iff.2 sub hT

#print axioms rkDisjoint_dual_null_detector
end InvariantsAndUniversality.MeasureGeometry.RieszKantorovich
end


noncomputable section
open Set Topology
open scoped InvariantsAndUniversality.MeasureGeometry.RieszKantorovich
namespace InvariantsAndUniversality.MeasureGeometry.RieszKantorovich
variable {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [Lattice Z] [IsOrderedAddMonoid Z] [HasSolidNorm Z]

/-- The usual principal band: absolute-value orthocomplement twice,
expressed by testing all nonnegative functionals. -/
def rkPrincipalBand (τ : StrongDual ℝ Z) : Set (StrongDual ℝ Z) :=
  {f | ∀ g≥0,τ⊓g=0→|f|⊓g=0}

theorem rkPrincipalBand_double_orth (τ f : StrongDual ℝ Z) (ht : 0≤τ) :
    f∈rkPrincipalBand τ ↔ ∀ g,|τ|⊓|g|=0→|f|⊓|g|=0 := by
  constructor
  · intro h g hg
    exact h |g| (abs_nonneg _) (by simpa only [abs_of_nonneg ht] using hg)
  · intro h g hg htg
    simpa only [abs_of_nonneg hg] using h g (by rwa [abs_of_nonneg ht,abs_of_nonneg hg])

theorem rkPrincipalBand_annihilates (τ f : StrongDual ℝ Z) (ht : 0≤τ)
    (h : f∈rkPrincipalBand τ) {x : Z} (hx : 0≤x) (hnull : τ x=0) :
    f x=0 := by
  let g := rkLocalize |f| (abs_nonneg f) x hx
  have hg := rkLocalize_positive |f| (abs_nonneg f) x hx
  have h1 : τ⊓g=0 := rkLocalize_inf_eq_zero_of_annihilate |f| τ (abs_nonneg f)
    ht x hx hnull
  have h0 : g=0 := (inf_eq_right.mpr hg.2).symm.trans (h g hg.1 h1)
  have he : g x=|f| x := rkLocalize_exact_on_cut |f| (abs_nonneg f) x hx hx 1 (by simp)
  have hz : |f| x=0 := by rw [← he,h0,zero_apply]
  exact abs_eq_zero.mp (le_antisymm ((rkDual_abs_eval f hx).trans_eq hz) (abs_nonneg _))

theorem rk_abs_annihilates_positive (τ f : StrongDual ℝ Z) (ht : 0≤τ)
    (h : ∀ x,0≤x→τ x=0→f x=0) {x : Z} (hx : 0≤x) (hnull : τ x=0) :
    |f| x=0 := by
  rw [abs,printed_dual_riesz_kantorovich_sup f (-f) hx]
  have hm := rkDual_positive_monotone ht
  have eq (y : Z) (hy : y∈Icc 0 x) : f y+(-f) (x-y)=0 := by
    have h0 : τ y=0 := (le_antisymm ((hm hy.2).trans_eq hnull) (ht hy.1))
    have hp : 0≤x-y := sub_nonneg.mpr hy.2
    have h1 : τ (x-y)=0 := by rw [map_sub,hnull,h0,sub_zero]
    rw [neg_apply,h y hy.1 h0,h (x-y) hp h1,neg_zero,add_zero]
  have he : ((fun y=>f y+(-f) (x-y)) '' Icc 0 x)={0} := by
    ext r
    exact ⟨fun ⟨y,hy,hp⟩=>(hp.symm.trans (eq y hy)),fun hr=>
      ⟨0,⟨le_rfl,hx⟩,(eq 0 ⟨le_rfl,hx⟩).trans hr.symm⟩⟩
  rw [he,csSup_singleton]

theorem rkPrincipalBand_annihilator [CompleteSpace Z] (hOC : rkOrderContinuousNorm Z)
    (τ f : StrongDual ℝ Z) (ht : 0≤τ) :
    f∈rkPrincipalBand τ ↔ ∀ x,0≤x→τ x=0→f x=0 := by
  constructor
  · intro h x hx hτ
    exact rkPrincipalBand_annihilates τ f ht h hx hτ
  · intro h g hg htg
    let v := |f|⊓g
    have hv : 0≤v := le_inf (abs_nonneg _) hg
    have ht' : τ⊓v=0 := le_antisymm
      ((inf_le_inf_left τ (inf_le_right (a:=|f|) (b:=g))).trans_eq htg)
      (le_inf ht hv)
    apply le_antisymm _ hv
    intro x hx
    obtain ⟨y,hy,hτ,hvxy⟩ := rkDisjoint_dual_null_detector hOC v τ hv ht ht' hx
    have he : |f| y=0 := rk_abs_annihilates_positive τ f ht h hy.1 hτ
    exact hvxy.trans (((rkDual_le_iff.mp (inf_le_left (a:=|f|) (b:=g))) hy.1).trans_eq he)

def rkWeakStarClosed (S : Set (StrongDual ℝ Z)) : Prop :=
  IsClosed (StrongDual.toWeakDual '' S)

/-- The forward direction of the printed closure theorem with the actual
weak-star topology, by an intersection of original predual hyperplanes. -/
theorem printed_weakStar_principalBands_closed_of_orderContinuous [CompleteSpace Z]
    (hOC : rkOrderContinuousNorm Z) (τ : StrongDual ℝ Z) (ht : 0≤τ) :
    rkWeakStarClosed (rkPrincipalBand τ) := by
  let X := {x : Z // 0≤x ∧ τ x=0}
  have he : StrongDual.toWeakDual '' rkPrincipalBand τ =
      ⋂ x : X,{f : WeakDual ℝ Z | f x.1=0} := by
    ext f
    constructor
    · rintro ⟨g,hg,rfl⟩
      apply mem_iInter.2
      intro x
      exact (rkPrincipalBand_annihilator hOC τ g ht).mp hg x.1 x.2.1 x.2.2
    · intro hf
      refine ⟨WeakDual.toStrongDual f,?_ ,?_⟩
      · apply (rkPrincipalBand_annihilator hOC τ _ ht).2
        intro x hx hτ
        exact mem_iInter.1 hf ⟨x,hx,hτ⟩
      · exact WeakDual.toWeakDual_toStrongDual f
  change IsClosed (StrongDual.toWeakDual '' rkPrincipalBand τ)
  rw [he]
  exact isClosed_iInter fun x=>isClosed_singleton.preimage (WeakDual.eval_continuous x.1)

#print axioms printed_weakStar_principalBands_closed_of_orderContinuous
end InvariantsAndUniversality.MeasureGeometry.RieszKantorovich
end


noncomputable section
open Set
open scoped BigOperators InvariantsAndUniversality.MeasureGeometry.RieszKantorovich
namespace InvariantsAndUniversality.MeasureGeometry.RieszKantorovich
variable {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [Lattice Z] [IsOrderedAddMonoid Z] [HasSolidNorm Z]

omit [NormedSpace ℝ Z] [HasSolidNorm Z] in
theorem rk_inf_add_eq_zero {x y z : Z} (hx : 0≤x) (hy : 0≤y) (hz : 0≤z)
    (hxy : x⊓y=0) (hxz : x⊓z=0) : x⊓(y+z)=0 := by
  let s := x⊓(y+z)
  have hs : 0≤s := le_inf hx (add_nonneg hy hz)
  obtain ⟨u,hu,v,hv,he⟩ := rk_interval_decompose hy hz (z:=s) ⟨hs,inf_le_right⟩
  have hux : u≤x := (le_add_of_nonneg_right hv.1).trans (he ▸ inf_le_left)
  have hvx : v≤x := (le_add_of_nonneg_left hu.1).trans (he ▸ inf_le_left)
  have hu0 : u=0 := (le_inf hux hu.2).trans_eq hxy |>.antisymm hu.1
  have hv0 : v=0 := (le_inf hvx hv.2).trans_eq hxz |>.antisymm hv.1
  change s=0
  rw [← he,hu0,hv0,add_zero]

omit [NormedSpace ℝ Z] [HasSolidNorm Z] in
theorem rk_inf_finset_sum_eq_zero {J : Type*} (s : Finset J) (v : J→Z)
    {w : Z} (hw : 0≤w) (hv : ∀ j∈s,0≤v j) (hd : ∀ j∈s,w⊓v j=0) :
    w⊓(∑ j∈s,v j)=0 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [inf_eq_right.mpr hw]
  | @insert j s h ih =>
    rw [Finset.sum_insert h]
    exact rk_inf_add_eq_zero hw (hv _ (Finset.mem_insert_self _ _))
      (Finset.sum_nonneg (fun j' hj'=>
        hv j' (Finset.mem_insert_of_mem hj'))) (hd _ (Finset.mem_insert_self _ _))
      (ih (fun j' hj'=>hv j' (Finset.mem_insert_of_mem hj'))
        (fun j' hj'=>hd j' (Finset.mem_insert_of_mem hj')))

omit [HasSolidNorm Z] in
theorem rk_smul_scalar_mono [PosSMulMono ℝ Z] {a b : ℝ} (h : a≤b) {x : Z} (hx : 0≤x) :
    a • x≤b • x := by
  apply sub_nonneg.mp
  rw [← sub_smul]
  exact smul_nonneg (sub_nonneg.mpr h) hx

omit [HasSolidNorm Z] in
theorem rk_inf_eq_zero_of_smul_inf_eq_zero [PosSMulMono ℝ Z] {x y : Z}
    (hx : 0≤x) (hy : 0≤y) (a : ℝ) (ha : 0<a) (h : x⊓(a • y)=0) :
    x⊓y=0 := by
  obtain ⟨n,hn⟩ := exists_nat_gt (1/a)
  have hc : 1≤(n:ℝ)*a := le_of_lt ((div_lt_iff₀ ha).mp hn)
  have hg : y≤n • (a • y) := by
    calc
      y = (1:ℝ) • y := (one_smul ℝ y).symm
      _ ≤ ((n:ℝ)*a) • y := rk_smul_scalar_mono hc hy
      _ = n • (a • y) := by rw [← smul_smul,Nat.cast_smul_eq_nsmul ℝ]
  exact le_antisymm ((inf_le_inf_left _ hg).trans_eq
    (rk_predual_inf_nsmul_zero hx (smul_nonneg ha.le hy) h n)) (le_inf hx hy)

omit [HasSolidNorm Z] in
/-- A finite panel of positive increments bounded in sum has bounded
overlap after subtracting a common positive cutoff. -/
theorem rk_bounded_overlap_of_finite_cap [PosSMulMono ℝ Z]
    {J : Type*} (s : Finset J) (u : J→Z) {x w : Z} (c : ℝ) (_hc : 0<c)
    (hx : 0≤x) (hw : 0≤w) (wX : w≤x) (hcap : (∑ i∈s,u i)≤x)
    (hlarge : 1<(s.card:ℝ)*c) (h : ∀ i∈s,w≤(u i-c • x)⁺) : w=0 := by
  classical
  let v (i : J) := (c • x-u i)⁺
  have hv (i : J) : 0≤v i := posPart_nonneg _
  have hd (i : J) (hi : i∈s) : w⊓v i=0 := by
    refine le_antisymm ((inf_le_inf_right _ (h i hi)).trans_eq ?_) (le_inf hw (hv i))
    have he : v i=(u i-c • x)⁻ := by
      change (c • x-u i)⁺=(-(u i-c • x))⁺
      rw [neg_sub]
    rw [he,posPart_inf_negPart_eq_zero]
  have hsum := rk_inf_finset_sum_eq_zero s v hw (fun i _=>hv i) hd
  have e : 0<(s.card:ℝ)*c-1 := sub_pos.mpr hlarge
  have hV : ((s.card:ℝ)*c-1) • x≤∑ i∈s,v i := by
    calc
      _ = (s.card:ℝ) • (c • x)-x := by rw [sub_smul,smul_smul,one_smul]
      _ ≤ (s.card:ℝ) • (c • x)-∑ i∈s,u i := sub_le_sub_left hcap _
      _ = ∑ i∈s,(c • x-u i) := by
        rw [Finset.sum_sub_distrib,Finset.sum_const, Nat.cast_smul_eq_nsmul ℝ]
      _ ≤ _ := Finset.sum_le_sum fun i _=>le_posPart _
  have hz : w⊓(((s.card:ℝ)*c-1) • x)=0 := le_antisymm
    ((inf_le_inf_left _ hV).trans_eq hsum) (le_inf hw (smul_nonneg e.le hx))
  exact (inf_eq_left.mpr wX).symm.trans (rk_inf_eq_zero_of_smul_inf_eq_zero hw hx _ e hz)

#print axioms rk_bounded_overlap_of_finite_cap
end InvariantsAndUniversality.MeasureGeometry.RieszKantorovich
end


noncomputable section
open Set Filter Topology
open scoped Topology BigOperators InvariantsAndUniversality.MeasureGeometry.RieszKantorovich
namespace InvariantsAndUniversality.MeasureGeometry.RieszKantorovich

private theorem rk_sparse_successors (a : ℕ→ℕ→ℝ) (b : ℕ→ℕ→ℝ)
    (hfinite : ∀ i ε,0<ε→{j | j≠i ∧ ε≤a i j}.Finite)
    (hp : ∀ i j,0<b i j) :
    ∃ s : ℕ→ℕ, StrictMono s ∧ ∀ i j,i<j→a (s i) (s j)<b i j := by
  classical
  have ex (n : ℕ) (prev : Fin n→ℕ) :
      ∃ k : ℕ, ∀ i : Fin n,prev i<k ∧ a (prev i) k < b i n := by
    let V (i : Fin n) := Iic (prev i) ∪ {k | k≠prev i ∧ b i n≤a (prev i) k}
    have hf (i : Fin n) : (V i).Finite :=
      (finite_le_nat _).union (hfinite (prev i) (b i n) (hp i n))
    obtain ⟨K,hK⟩ := (Set.finite_iUnion hf).bddAbove
    refine ⟨K+1,fun i=>?_⟩
    have hn : K+1∉V i := fun H=>Nat.not_succ_le_self K (hK (mem_iUnion.2 ⟨i,H⟩))
    have hl : prev i<K+1 := lt_of_not_ge fun hh=>hn (Or.inl hh)
    exact ⟨hl,lt_of_not_ge fun hh=>hn (Or.inr ⟨hl.ne',hh⟩)⟩
  let next (n : ℕ) (rec : ∀ m : ℕ,m<n→ℕ) :=
    Classical.choose (ex n (fun j : Fin n=>rec _ j.isLt))
  let s : ℕ→ℕ := fun n=>Nat.strongRecOn n next
  have h (i j : ℕ) (hij : i<j) : s i<s j ∧ a (s i) (s j)<b i j := by
    have H := Classical.choose_spec (ex j (fun k : Fin j=>s k)) ⟨i,hij⟩
    have eq : s j = Classical.choose (ex j (fun k : Fin j=>s k)) :=
      Nat.strongRecOn_eq next j
    simpa only [← eq] using H
  exact ⟨s,fun i j hij=>(h i j hij).1,fun i j hij=>(h i j hij).2⟩

variable {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z]
  [Lattice Z] [IsOrderedAddMonoid Z] [HasSolidNorm Z]

omit [NormedSpace ℝ Z] in
/-- If each fixed input has only finitely many appreciable overlaps with
the rest of a sequence, remove actual summable overlap fragments. -/
theorem rk_disjointize_small_overlaps (v : ℕ→Z) {bound : Z}
    (hv : ∀ n,0≤v n) (hb : ∀ n,v n≤bound) (δ : ℝ) (hδ : 0<δ)
    (hn : ∀ n,δ≤‖v n‖)
    (hF : ∀ i ε,0<ε→{j | j≠i ∧ ε≤‖v i⊓v j‖}.Finite) :
    ∃ w : ℕ→Z,(∀ n,0≤w n ∧ w n≤bound ∧ δ/2≤‖w n‖) ∧
      ∀ i j,i≠j→w i⊓w j=0 := by
  classical
  let e (n : ℕ) : ℝ := (1/2:ℝ)^n
  have e0 (n : ℕ) : 0<e n := pow_pos (by norm_num) _
  have e1 (n : ℕ) : e n≤1 := pow_le_one₀ (show 0≤(1/2:ℝ) by norm_num) (by norm_num)
  have hsE : HasSum e 2 := by
    convert hasSum_geometric_of_lt_one (r:=(1/2:ℝ)) (by norm_num) (by norm_num) using 1
    norm_num
  let b (i j : ℕ) := δ/8*e i*e j
  obtain ⟨s,sm,se⟩ := rk_sparse_successors (fun i j=>‖v i⊓v j‖) b hF
    (fun i j=>mul_pos (mul_pos (by positivity) (e0 i)) (e0 j))
  let p (i j : ℕ) : Z := if i=j then 0 else v (s i)⊓v (s j)
  have pn (i j : ℕ) : 0≤p i j := by
    unfold p
    split
    · exact le_rfl
    · exact le_inf (hv _) (hv _)
  have pb (i j : ℕ) : ‖p i j‖≤b i j := by
    rcases lt_trichotomy i j with hij|rfl|hji
    · rw [show p i j=v (s i)⊓v (s j) by simp [p,hij.ne]]
      exact (se i j hij).le
    · simp only [p,ite_eq_left rfl,norm_zero]
      exact (mul_pos (mul_pos (by positivity) (e0 i)) (e0 i)).le
    · rw [show p i j=v (s j)⊓v (s i) by simp [p,hji.ne',inf_comm]]
      exact (se j i hji).le.trans_eq (by dsimp [b]; ring)
  have bSum (i : ℕ) : HasSum (b i) (δ/8*e i*2) := hsE.mul_left _
  have ps (i : ℕ) : Summable (p i) := (bSum i).summable.of_norm_bounded (pb i)
  let r (i : ℕ) := ∑' j,p i j
  have r0 (i : ℕ) : 0≤r i := tsum_nonneg (pn i)
  have rp (i j : ℕ) (hij : i≠j) : v (s i)⊓v (s j)≤r i := by
    simpa only [p,ite_eq_right hij] using (ps i).le_tsum j (fun n _=>pn i n)
  have rn (i : ℕ) : ‖r i‖≤δ/4 := by
    apply (tsum_of_norm_bounded (bSum i) (pb i)).trans
    have hh := mul_le_mul_of_nonneg_left (e1 i) (show 0≤δ/8 by positivity)
    linarith only [hh]
  let w (i : ℕ) := (v (s i)-r i)⁺
  have w0 (i : ℕ) : 0≤w i := posPart_nonneg _
  have wv (i : ℕ) : w i≤v (s i) := sup_le (sub_le_self _ (r0 i)) (hv _)
  have wn (i : ℕ) : δ/2≤‖w i‖ := by
    have hD : ‖v (s i)-w i‖≤‖r i‖ := by
      have hh := norm_sup_sub_sup_le_norm (v (s i)) (v (s i)-r i) 0
      rw [sub_sub_cancel] at hh
      simpa only [w,posPart_def,sup_eq_left.mpr (hv _)] using hh
    have hB : ‖v (s i)‖≤‖v (s i)-w i‖+‖w i‖ := by
      simpa only [sub_add_cancel] using norm_add_le (v (s i)-w i) (w i)
    linarith only [hB,hD,rn i,hn (s i),hδ]
  have wdiff (i j : ℕ) (hij : i≠j) : w i≤(v (s i)-v (s j))⁺ := by
    have he := posPart_mono (sub_le_sub_left (rp i j hij) (v (s i)))
    change (v (s i)-r i)⁺ ≤ (v (s i)-(v (s i)⊓v (s j)))⁺ at he
    rw [sub_inf,sub_self,sup_comm 0,← posPart_def,posPart_eq_self.2 (posPart_nonneg _)] at he
    exact he
  refine ⟨w,fun i=>⟨w0 i,(wv i).trans (hb _),wn i⟩,fun i j hij=>?_⟩
  apply le_antisymm _ (le_inf (w0 i) (w0 j))
  refine (inf_le_inf (wdiff i j hij) (wdiff j i hij.symm)).trans_eq ?_
  have eq : (v (s j)-v (s i))⁺=(v (s i)-v (s j))⁻ := by
    change (v (s j)-v (s i))⁺=(-(v (s i)-v (s j)))⁺
    rw [neg_sub]
  rw [eq,posPart_inf_negPart_eq_zero]

#print axioms rk_disjointize_small_overlaps
end InvariantsAndUniversality.MeasureGeometry.RieszKantorovich
end



noncomputable section
open Set Function
open scoped BigOperators InvariantsAndUniversality.MeasureGeometry.RieszKantorovich
namespace InvariantsAndUniversality.MeasureGeometry.RieszKantorovich
variable {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z]
  [Lattice Z] [IsOrderedAddMonoid Z] [HasSolidNorm Z]

/-- No k+1 distinct cells have a common strictly positive minorant. -/
def rkOverlapAtMost (v : ℕ→Z) (k : ℕ) : Prop :=
  ∀ T : Finset ℕ,T.card=k+1→∀ y : Z,0≤y→(∀ i∈T,y≤v i)→y=0

omit [NormedSpace ℝ Z] in
theorem rk_bounded_overlap_disjointify (k : ℕ) (v : ℕ→Z) {x : Z}
    (hv : ∀ n,0≤v n) (hx : ∀ n,v n≤x) (hK : rkOverlapAtMost v k)
    {δ : ℝ} (hδ : 0<δ) (hN : ∀ n,δ≤‖v n‖) :
    ∃ ε>0, ∃ w : ℕ→Z,(∀ n,0≤w n ∧ w n≤x ∧ ε≤‖w n‖) ∧
      ∀ i j,i≠j→w i⊓w j=0 := by
  classical
  induction k generalizing v δ with
  | zero =>
    have hz : v 0=0 := hK {0} (by simp) _ (hv 0) (by
      intro i hi
      obtain rfl : i=0 := Finset.mem_singleton.mp hi
      exact le_rfl)
    exact False.elim ((not_le_of_gt hδ) (by simpa only [hz,norm_zero] using hN 0))
  | succ k ih =>
    by_cases hF : ∀ i ε,0<ε→{j | j≠i ∧ ε≤‖v i⊓v j‖}.Finite
    · obtain ⟨w,hw,hd⟩ := rk_disjointize_small_overlaps v hv hx δ hδ hN hF
      exact ⟨δ/2,by positivity,w,hw,hd⟩
    · push Not at hF
      obtain ⟨i,ε,hε,hInf⟩ := hF
      let J : Set ℕ := {j | j≠i ∧ ε≤‖v i⊓v j‖}
      have hiJ : J.Infinite := hInf
      let : Infinite J := hiJ.to_subtype
      let e : ℕ↪J := Infinite.natEmbedding J
      let j (n : ℕ) : ℕ := (e n).1
      have hj : Injective j := fun _ _ h=>e.injective (Subtype.ext h)
      have ht (n : ℕ) : j n≠i ∧ ε≤‖v i⊓v (j n)‖ := (e n).2
      let w (n : ℕ) := v i⊓v (j n)
      have hsmall : rkOverlapAtMost w k := by
        intro T hT z hz hbound
        have hin : i∉T.image j := by
          intro hh
          obtain ⟨n,_,he⟩ := Finset.mem_image.mp hh
          exact (ht n).1 he
        have hTa : (insert i (T.image j)).card=k+1+1 := by
          rw [Finset.card_insert_of_notMem hin,Finset.card_image_of_injective _ hj,hT]
        apply hK _ hTa z hz
        intro m hm
        rcases Finset.mem_insert.1 hm with rfl|hm
        · obtain ⟨n,hn⟩ := Finset.card_pos.mp (show 0<T.card by omega)
          exact (hbound n hn).trans inf_le_left
        · obtain ⟨n,hn,rfl⟩ := Finset.mem_image.1 hm
          exact (hbound n hn).trans inf_le_right
      exact ih w (fun n=>le_inf (hv _) (hv _))
        (fun _=>inf_le_left.trans (hx i)) hsmall hε (fun n=>(ht n).2)

theorem rk_order_bounded_positive_sums_disjointify [PosSMulMono ℝ Z]
    (u : ℕ→Z) {x : Z} (hx : 0≤x) (hu : ∀ n,0≤u n)
    (hcap : ∀ T : Finset ℕ,(∑ i∈T,u i)≤x) {δ : ℝ} (hδ : 0<δ) (hN : ∀ n,δ≤‖u n‖) :
    ∃ ε>0, ∃ w : ℕ→Z,(∀ n,0≤w n ∧ w n≤x ∧ ε≤‖w n‖) ∧
      ∀ i j,i≠j→w i⊓w j=0 := by
  classical
  let c : ℝ := δ/(2*(‖x‖+1))
  have c0 : 0<c := div_pos hδ (by positivity)
  have hc : c*‖x‖≤δ/2 := by
    have hp : 0<‖x‖+1 := by positivity
    have he : c*(‖x‖+1)=δ/2 := by
      unfold c
      field_simp
    linarith only [he,c0]
  let v (n : ℕ) := (u n-c • x)⁺
  have hv (n : ℕ) : 0≤v n := posPart_nonneg _
  have vu (n : ℕ) : v n≤u n := sup_le (sub_le_self _ (smul_nonneg c0.le hx)) (hu n)
  have vx (n : ℕ) : v n≤x := (vu n).trans (by simpa only [Finset.sum_singleton] using hcap {n})
  have vN (n : ℕ) : δ/2≤‖v n‖ := by
    have he := norm_sup_sub_sup_le_norm (u n) (u n-c • x) 0
    rw [sub_sub_cancel,norm_smul,Real.norm_eq_abs,abs_of_nonneg c0.le] at he
    have hTv : ‖u n-v n‖≤c*‖x‖ := by
      simpa only [v,posPart_def,sup_eq_left.mpr (hu n)] using he
    have hB : ‖u n‖≤‖u n-v n‖+‖v n‖ := by
      simpa only [sub_add_cancel] using norm_add_le (u n-v n) (v n)
    linarith only [hB,hTv,hc,hN n]
  obtain ⟨k,hk⟩ := exists_nat_gt (1/c)
  have hk' : 1<(k:ℝ)*c := (div_lt_iff₀ c0).mp hk
  have hlarge : 1<((k+1:ℕ):ℝ)*c :=
    hk'.trans_le (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.le_succ _)) c0.le)
  have hK : rkOverlapAtMost v k := by
    intro T hT y hy h
    obtain ⟨i,hi⟩ := Finset.card_pos.mp (show 0<T.card by omega)
    exact rk_bounded_overlap_of_finite_cap T u c c0 hx hy ((h i hi).trans (vx i)) (hcap T)
      (hT ▸ hlarge) h
  exact rk_bounded_overlap_disjointify k v hv vx hK (by positivity) vN

#print axioms rk_order_bounded_positive_sums_disjointify
end InvariantsAndUniversality.MeasureGeometry.RieszKantorovich
end




noncomputable section
open Set Filter Topology
open scoped Topology BigOperators
namespace InvariantsAndUniversality.MeasureGeometry.RieszKantorovich
universe u v
variable {Z : Type u} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z]
  [Lattice Z] [IsOrderedAddMonoid Z] [HasSolidNorm Z] [PosSMulMono ℝ Z]

def rkHasDisjointNormWitness (Z : Type*) [NormedAddCommGroup Z] [Lattice Z] : Prop :=
  ∃ x : Z,0≤x ∧ ∃ ε>0, ∃ w : ℕ→Z,
    (∀ n,0≤w n ∧ w n≤x ∧ ε≤‖w n‖) ∧ ∀ i j,i≠j→w i⊓w j=0

/-- The bounded-disjoint-sequence test implies norm convergence of
arbitrary upward-directed order-bounded sets. A failure of its tail
estimate yields actual norm-large successive positive increments. -/
theorem rkDirectedLUB_of_noDisjointWitness (hn : ¬ rkHasDisjointNormWitness Z)
    {S : Set Z} (hS : S.Nonempty) (hdir : DirectedOn (·≤·) S) (hb : BddAbove S) :
    ∃ s,IsLUB S s ∧ s∈closure S := by
  classical
  have approx : ∀ ε : ℝ,0<ε→∃ s∈S,∀ t∈S,s≤t→‖t-s‖<ε := by
    by_contra! bad
    obtain ⟨ε,hep,hstep⟩ := bad
    choose t ht hle hN using hstep
    obtain ⟨a,ha⟩ := hS
    obtain ⟨b,hb⟩ := hb
    let f : ℕ→S := fun n=>Nat.rec ⟨a,ha⟩ (fun _ p=>⟨t p.1 p.2,ht p.1 p.2⟩) n
    let u (n : ℕ) : Z := (f (n+1)).1-(f n).1
    have hu (n : ℕ) : 0≤u n := sub_nonneg.mpr (hle (f n).1 (f n).2)
    have hNu (n : ℕ) : ε≤‖u n‖ := hN (f n).1 (f n).2
    have telesc (n : ℕ) : (∑ i∈Finset.range n,u i)=(f n).1-(f 0).1 := by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [Finset.sum_range_succ,ih]
        dsimp only [u]
        abel
    have hB : ∀ T : Finset ℕ,(∑ i∈T,u i)≤b-a := by
      intro T
      obtain ⟨n,hn⟩ := Finset.exists_nat_subset_range T
      refine (Finset.sum_le_sum_of_subset_of_nonneg hn (fun i _ _=>hu i)).trans ?_
      rw [telesc]
      exact sub_le_sub_right (hb (f n).2) _
    have hz : 0≤b-a := sub_nonneg.mpr (hb ha)
    obtain ⟨r,hr,w,hw,hd⟩ := rk_order_bounded_positive_sums_disjointify u hz hu hB hep hNu
    exact hn ⟨b-a,hz,r,hr,w,hw,hd⟩
  let e (n : ℕ) : ℝ := 1/((n:ℝ)+1)
  have ep (n : ℕ) : 0<e n := one_div_pos.mpr (by positivity)
  have et : Tendsto e atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose s hs hh using fun n=>approx (e n) (ep n)
  have cs : CauchySeq s := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N,hN⟩ := eventually_atTop.1 (et (Iio_mem_nhds (show (0:ℝ)<ε/2 by positivity)))
    refine ⟨N,fun i hi j hj=>?_⟩
    obtain ⟨t,ht,hit,hjt⟩ := hdir _ (hs i) _ (hs j)
    have hi' := (hh i t ht hit).trans (hN i hi)
    have hj' := (hh j t ht hjt).trans (hN j hj)
    have hd := dist_triangle (s i) t (s j)
    rw [dist_comm (s i) t,dist_eq_norm,dist_eq_norm,dist_eq_norm] at hd
    rw [dist_eq_norm]
    linarith only [hd,hi',hj']
  obtain ⟨L,hL⟩ := cauchySeq_tendsto_of_complete cs
  have ub : L∈upperBounds S := by
    intro a ha
    have H (n : ℕ) : ∃ r∈S,s n≤r ∧ a≤r := by
      obtain ⟨r,hr,hsr,har⟩ := hdir _ (hs n) _ ha
      exact ⟨r,hr,hsr,har⟩
    choose r hr hsr har using H
    have normt : Tendsto (fun n=>‖r n-s n‖) atTop (𝓝 0) :=
      squeeze_zero (fun _=>norm_nonneg _) (fun n=>(hh n _ (hr n) (hsr n)).le) et
    have ht : Tendsto (fun n=>r n-s n) atTop (𝓝 0) := tendsto_zero_iff_norm_tendsto_zero.mpr normt
    have hrL : Tendsto r atTop (𝓝 L) := by simpa only [sub_add_cancel,zero_add] using ht.add hL
    exact ge_of_tendsto' hrL har
  refine ⟨L,⟨ub,?_⟩,mem_closure_of_tendsto hL (Eventually.of_forall hs)⟩
  intro y hy
  exact le_of_tendsto' hL fun n=>hy (hs n)

theorem rk_orderContinuous_of_noDisjointWitness (hn : ¬ rkHasDisjointNormWitness Z) :
    rkOrderContinuousNorm Z := by
  intro D hd hdir hg ε hε
  let S : Set Z := (fun z : Z=>-z) '' D
  have hS : S.Nonempty := hd.image _
  have hSdir : DirectedOn (·≤·) S := by
    rintro _ ⟨u,hu,rfl⟩ _ ⟨v,hv,rfl⟩
    obtain ⟨w,hw,huv,hvw⟩ := hdir u hu v hv
    exact ⟨-w,⟨w,hw,rfl⟩,neg_le_neg huv,neg_le_neg hvw⟩
  have hS0 : IsLUB S 0 := by
    refine ⟨?_,?_⟩
    · rintro _ ⟨v,hv,rfl⟩
      exact neg_nonpos.mpr (hg.1 hv)
    · intro z hz
      apply neg_nonpos.mp
      apply hg.2
      intro w hw
      exact neg_le.mp (hz ⟨w,hw,rfl⟩)
  obtain ⟨s,hs,hc⟩ := rkDirectedLUB_of_noDisjointWitness hn hS hSdir ⟨0,hS0.1⟩
  have e : s=0 := hs.unique hS0
  obtain ⟨r,⟨d,hd,rfl⟩,hr⟩ := Metric.mem_closure_iff.1 (e ▸ hc) ε hε
  exact ⟨d,hd,by simpa only [dist_zero_left,dist_zero_right,norm_neg] using hr⟩

theorem rk_disjointNormWitness_of_not_orderContinuous (h : ¬ rkOrderContinuousNorm Z) :
    rkHasDisjointNormWitness Z :=
  Classical.byContradiction fun n=>h (rk_orderContinuous_of_noDisjointWitness n)


omit [NormedSpace ℝ Z] [CompleteSpace Z] [PosSMulMono ℝ Z] in
/-- Arbitrary-index decreasing nets on the original predual, with no
sequential or countability restriction. -/
theorem rk_norm_tendsto_zero_on_decreasing_net
    (hOC : rkOrderContinuousNorm Z) {ι : Type v}
    [Nonempty ι] [Preorder ι] [IsDirectedOrder ι] (s : ι→Z)
    (hs : Antitone s) (hzero : IsGLB (range s) 0) :
    Tendsto (fun i=>‖s i‖) atTop (𝓝 0) := by
  have hdir : DirectedOn (·≥·) (range s) := by
    rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩
    obtain ⟨k,hi,hj⟩ := exists_ge_ge i j
    exact ⟨s k,mem_range_self k,hs hi,hs hj⟩
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨_,⟨i,rfl⟩,he⟩ := hOC _ (range_nonempty _) hdir hzero ε hε
  refine eventually_atTop.2 ⟨i,fun j hij=>?_⟩
  rw [dist_zero_right,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _)]
  exact (norm_le_norm_of_abs_le_abs (by
    rw [abs_of_nonneg (hzero.1 (mem_range_self j)),abs_of_nonneg (hzero.1 (mem_range_self i))]
    exact hs hij)).trans_lt he

omit [NormedSpace ℝ Z] [CompleteSpace Z] [PosSMulMono ℝ Z] in
theorem rk_orderContinuousNorm_iff_decreasing_nets :
    rkOrderContinuousNorm Z ↔
      ∀ (ι : Type u) [Nonempty ι] [Preorder ι] [IsDirectedOrder ι]
        (s : ι→Z),Antitone s→IsGLB (range s) 0→Tendsto (fun i=>‖s i‖) atTop (𝓝 0) := by
  constructor
  · intro h ι _ _ _ s
    exact rk_norm_tendsto_zero_on_decreasing_net h s
  · intro h D hD hdir hg ε hε
    let ι := OrderDual ↥D
    let : Nonempty ι := hD.to_subtype
    let : IsDirectedOrder ι := ⟨fun i j=>by
      obtain ⟨k,hk,hi,hj⟩ := hdir (OrderDual.ofDual i).1 (OrderDual.ofDual i).2
        (OrderDual.ofDual j).1 (OrderDual.ofDual j).2
      exact ⟨OrderDual.toDual ⟨k,hk⟩,hi,hj⟩⟩
    let s (i : ι) : Z := (OrderDual.ofDual i).1
    have eq : range s=D := by
      ext x
      exact ⟨fun ⟨i,hi⟩=>hi ▸ (OrderDual.ofDual i).2,fun hx=>⟨OrderDual.toDual ⟨x,hx⟩,rfl⟩⟩
    have hh := h ι s (fun _ _ hij=>hij) (eq.symm ▸ hg)
    obtain ⟨i,hi⟩ := (Metric.tendsto_nhds.mp hh ε hε).exists
    refine ⟨s i,(OrderDual.ofDual i).2,?_⟩
    simpa only [dist_zero_right,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _)] using hi

#print axioms rk_orderContinuousNorm_iff_decreasing_nets
#print axioms rk_disjointNormWitness_of_not_orderContinuous
end InvariantsAndUniversality.MeasureGeometry.RieszKantorovich
end


noncomputable section
open Set Filter Topology Metric
open scoped Topology BigOperators InvariantsAndUniversality.MeasureGeometry.RieszKantorovich
namespace InvariantsAndUniversality.MeasureGeometry.RieszKantorovich
variable {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z]
  [Lattice Z] [IsOrderedAddMonoid Z] [HasSolidNorm Z] [PosSMulMono ℝ Z]

scoped instance rkDualPosSMulMono : PosSMulMono ℝ (StrongDual ℝ Z) where
  smul_le_smul_of_nonneg_left c hc f g h := by
    intro x hx
    change c*f x≤c*g x
    exact mul_le_mul_of_nonneg_left (h hx) hc

omit [CompleteSpace Z] [PosSMulMono ℝ Z] in
/-- A concrete norm-bounded disjoint witness produces a genuinely nonclosed
principal band, by a weak-star tail cluster, not a sequential limit. -/
theorem rk_nonclosed_principalBand_of_disjointWitness (H : rkHasDisjointNormWitness Z) :
    ∃ τ : StrongDual ℝ Z,0≤τ ∧ ¬rkWeakStarClosed (rkPrincipalBand τ) := by
  obtain ⟨x,hx,δ,hδ,a,ha,hd⟩ := H
  have hN (n : ℕ) : ∃ f : StrongDual ℝ Z,‖f‖=1 ∧ f (a n)=‖a n‖ :=
    exists_dual_vector ℝ (a n) (ne_of_gt (hδ.trans_le (ha n).2.2))
  choose f hf hfa using hN
  let b (n : ℕ) : StrongDual ℝ Z := rkLocalize |f n| (abs_nonneg _) (a n) (ha n).1
  have hb0 (n : ℕ) : 0≤b n := (rkLocalize_positive _ _ _ _).1
  have hb1 (n : ℕ) : ‖b n‖≤1 := by
    have h : ‖b n‖≤‖|f n|‖ := norm_le_norm_of_abs_le_abs (by
      rw [abs_of_nonneg (hb0 n),abs_abs]
      exact (rkLocalize_positive _ _ _ _).2)
    simpa only [rkDual_norm_abs,hf n] using h
  have bx (n : ℕ) : δ≤b n x := by
    apply ((ha n).2.2.trans ?_).trans (rkDual_positive_monotone (hb0 n) (ha n).2.1)
    calc
      ‖a n‖ = f n (a n) := (hfa n).symm
      _ ≤ |f n| (a n) := (le_abs_self _).trans (rkDual_abs_eval (f n) (ha n).1)
      _ = b n (a n) := (rkLocalize_exact_on_cut _ _ _ _ (ha n).1 1 (by simp)).symm
  have ba (i j : ℕ) (h : i≠j) : b i (a j)=0 :=
    rkLocalize_apply_of_predual_disjoint _ _ (ha i).1 (ha j).1 (hd j i h.symm)
  let e (n : ℕ) : ℝ := (1/2:ℝ)^n
  have e0 (n : ℕ) : 0<e n := pow_pos (by norm_num) _
  have e1 (n : ℕ) : e n≤1 := pow_le_one₀ (show 0≤(1/2:ℝ) by norm_num) (by norm_num)
  let k (n : ℕ) := e n • b n
  have k0 (n : ℕ) : 0≤k n := smul_nonneg (e0 n).le (hb0 n)
  have kB (n : ℕ) : k n≤b n := rk_smul_scalar_mono (e1 n) (hb0 n) |>.trans_eq (one_smul ℝ _)
  have sk : Summable k := (summable_geometric_of_lt_one (r:=(1/2:ℝ)) (by norm_num)
    (by norm_num)).of_norm_bounded (fun n=>by
      rw [show ‖k n‖=e n*‖b n‖ by simp only [k,norm_smul,Real.norm_eq_abs,abs_of_nonneg (e0 n).le]]
      exact (mul_le_mul_of_nonneg_left (hb1 n) (e0 n).le).trans_eq (mul_one _))
  let τ := ∑' n,k n
  have τ0 : 0≤τ := tsum_nonneg k0
  have τB (n : ℕ) : k n≤τ := sk.le_tsum n (fun j _=>k0 j)
  have hb (n : ℕ) : b n∈rkPrincipalBand τ := by
    intro u hu hτu
    have cut0 : u⊓k n=0 := le_antisymm
      ((inf_le_inf_left _ (τB n)).trans_eq (by simpa only [inf_comm] using hτu))
      (le_inf hu (k0 n))
    have H := rk_inf_eq_zero_of_smul_inf_eq_zero hu (hb0 n) (e n) (e0 n) cut0
    rw [abs_of_nonneg (hb0 n),inf_comm]
    exact H
  let bW (n : ℕ) : WeakDual ℝ Z := (b n).toWeakDual
  let C := WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual ℝ Z) 1
  have hC : IsCompact C := WeakDual.isCompact_closedBall 0 1
  have hCB (n : ℕ) : bW n∈C := by
    change (b n).toWeakDual.toStrongDual∈Metric.closedBall (0 : StrongDual ℝ Z) 1
    rw [StrongDual.toStrongDual_toWeakDual,Metric.mem_closedBall,dist_zero_right]
    exact hb1 n
  have hmem : C∈Filter.map bW atTop := Filter.mem_map.mpr (Eventually.of_forall hCB)
  obtain ⟨gW,_,hG⟩ := hC.exists_clusterPt (f:=Filter.map bW atTop)
    (le_principal_iff.2 hmem)
  let g := gW.toStrongDual
  have keep (D : Set (WeakDual ℝ Z)) (hD : IsClosed D)
      (h : ∀ᶠ n in atTop,bW n∈D) : gW∈D :=
    hD.closure_subset (hG.mem_closure_of_mem D (Filter.mem_map.mpr h))
  have g0 : 0≤g := by
    intro y hy
    exact keep _ (isClosed_le continuous_const (WeakDual.eval_continuous y))
      (Eventually.of_forall fun n=>show 0≤b n y from (hb0 n) hy)
  have gx : δ≤g x :=
    keep _ (isClosed_le continuous_const (WeakDual.eval_continuous x)) (Eventually.of_forall bx)
  have ga (j : ℕ) : g (a j)=0 :=
    keep _ (isClosed_singleton.preimage (WeakDual.eval_continuous (a j))) (by
      filter_upwards [eventually_gt_atTop j] with n hn
      exact ba n j hn.ne')
  have gτ : g⊓τ=0 := by
    let u := g⊓τ
    have u0 : 0≤u := le_inf g0 τ0
    have ua (n : ℕ) : u (a n)=0 :=
      le_antisymm (((rkDual_le_iff.mp (inf_le_left (a:=g) (b:=τ))) (ha n).1).trans_eq (ga n))
        (u0 (ha n).1)
    have ub (n : ℕ) : u⊓b n=0 :=
      rkLocalize_inf_eq_zero_of_annihilate _ u (abs_nonneg _) u0 _ (ha n).1 (ua n)
    have uk (n : ℕ) : u⊓k n=0 :=
      le_antisymm ((inf_le_inf_left _ (kB n)).trans_eq (ub n)) (le_inf u0 (k0 n))
    have hz (n : ℕ) : u⊓(∑ j∈Finset.range n,k j)=0 :=
      rk_inf_finset_sum_eq_zero _ _ u0 (fun i _=>k0 i) (fun i _=>uk i)
    have ht : Tendsto (fun n=>u⊓(∑ j∈Finset.range n,k j)) atTop (𝓝 (u⊓τ)) :=
      (((continuous_const : Continuous fun _ : StrongDual ℝ Z=>u).inf continuous_id).tendsto τ).comp
        sk.hasSum.tendsto_sum_nat
    have eq : u⊓τ=0 := tendsto_nhds_unique ht (by simpa only [hz] using tendsto_const_nhds (x:=(0:StrongDual ℝ Z)))
    exact (inf_eq_left.mpr inf_le_right).symm.trans eq
  refine ⟨τ,τ0,fun hC=>?_⟩
  have hgW : gW∈StrongDual.toWeakDual '' rkPrincipalBand τ :=
    keep _ hC (Eventually.of_forall fun n=>⟨b n,hb n,rfl⟩)
  obtain ⟨l,hl,he⟩ := hgW
  have hl' : l=g := by simpa only [g,StrongDual.toStrongDual_toWeakDual] using congrArg WeakDual.toStrongDual he
  have hg : g∈rkPrincipalBand τ := hl' ▸ hl
  have z : |g|⊓g=0 := hg g g0 (by simpa only [inf_comm] using gτ)
  rw [abs_of_nonneg g0,inf_idem] at z
  rw [z,zero_apply] at gx
  exact (not_le_of_gt hδ) gx

theorem printed_closure_of_principal_bands_11_8_5 :
    (∀ τ : StrongDual ℝ Z,0≤τ → rkWeakStarClosed (rkPrincipalBand τ)) ↔
      rkOrderContinuousNorm Z := by
  constructor
  · intro h
    by_contra hn
    obtain ⟨τ,hτ,hcl⟩ := rk_nonclosed_principalBand_of_disjointWitness
      (rk_disjointNormWitness_of_not_orderContinuous hn)
    exact hcl (h τ hτ)
  · intro h τ hτ
    exact printed_weakStar_principalBands_closed_of_orderContinuous h τ hτ


/-- Equivalently, take generators of either sign and pass to their absolute
values in the Banach lattice dual. -/
theorem printed_closure_of_all_principal_bands_11_8_5 :
    (∀ f : StrongDual ℝ Z,rkWeakStarClosed (rkPrincipalBand |f|)) ↔
      rkOrderContinuousNorm Z := by
  rw [← printed_closure_of_principal_bands_11_8_5]
  constructor
  · intro h τ hτ
    simpa only [abs_of_nonneg hτ] using h τ
  · intro h f
    exact h |f| (abs_nonneg _)

#print axioms printed_closure_of_all_principal_bands_11_8_5
#print axioms rk_nonclosed_principalBand_of_disjointWitness
#print axioms printed_closure_of_principal_bands_11_8_5
end InvariantsAndUniversality.MeasureGeometry.RieszKantorovich
end
