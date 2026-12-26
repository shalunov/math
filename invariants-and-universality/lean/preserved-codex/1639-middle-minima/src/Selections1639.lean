import WordImages1639

/-! Choose images on every cyclic level in one fixed section group. The choice is constrained wherever a word represents the guest. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
noncomputable section
open Cardinal IU.Root.Packing IU.Root.Ch17.JointGroups IU.Root.Ch17.JointGroups.Boundary
open scoped commutatorElement
open EastonBV EastonBV.Name IU1632
namespace IU1639.NamedGroup.Middle
universe u
variable {κ : Cardinal.{u}} {B : Type u} [CompleteBooleanAlgebra B] {p q r : B}
variable {C : Type u} [CommGroup C] {G H : Type u} [Group G] [Group H]
    {m n : ℕ}
variable {T : Canvas κ B C} {K : Fiber κ B} {hg : ClassTwo K.Point}
  {U : Projection T K.congruence hg} {a : SmallDivisible κ} {x y : K.Point}
variable {l : ℕ} {W : U.Basis n l} {j : Subgroup.center K.Point →* H}
  {f : W.S → H} {E F : Set W.S}
variable {R : Roster κ B H}

def Selects (W : U.Basis n l) (j : Subgroup.center K.Point →* H) (f : W.S → H)
    (R : Roster κ B H) (e : K.Point → (fib R ⊤).Point) : Prop :=
  ∀ x p, ∀ z ∈ trace W j f p, p ≤ K.congruence.eq x z.1 →
    p ≤ (fib R ⊤).congruence.eq (e x) (pointHom R ⊤ z.2)

theorem select_images (h : Matches W j f) (ha : Agrees R.D j) :
    ∃ e, Selects W j f R e := by
  let L := fib R ⊤
  let P (x : K.Point) (p : B) (v : L.Point) := ∃ z ∈ trace W j f p,
    p ≤ K.congruence.eq x z.1 ∧ v = pointHom R ⊤ z.2
  have hm (x) : ∀ {s t y}, s ≤ t → P x t y → P x s y := by
    rintro s t y e ⟨z,hz,he,hv⟩
    exact ⟨z,trace_down e hz,e.trans he,hv⟩
  choose e he using fun x => pick L (P x) (hm x)
  refine ⟨e,fun x p z hz hx => ?_⟩
  have hv := he x p le_top (fun q hq hqp =>
    ⟨q,hq,le_rfl,_,z,trace_down hqp hz,hqp.trans hx,rfl⟩)
  refine by_pieces fun q hq hqp => ?_
  obtain ⟨s,hs,hsq,y,⟨w,hw,hw',rfl⟩,hy⟩ := hv q hq hqp
  exact ⟨_,hs,hsq,joinEq hy ((pt_iff R le_top _ _).mpr (trace_fun h ha hw
    (trace_down (hsq.trans hqp) hz) (joinEq (flipEq hw') ((hsq.trans hqp).trans hx))))⟩

variable {e : K.Point → (fib R ⊤).Point}

theorem Selects.preserves (he : Selects W j f R e)
    (hx : U.value p x a) (ha : a ∈ level U.chart l.factorial p)
    (h : p ≤ K.congruence.eq x y) : p ≤ (fib R ⊤).congruence.eq (e x) (e y) := by
  refine by_pieces fun q hq hqp => ?_
  obtain ⟨r,hr,hrq,z,hz,hz'⟩ := hit W j f hx ha q hq hqp
  exact ⟨_,hr,hrq,joinEq (he x _ z hz hz')
    (flipEq (he y _ z hz (joinEq (flipEq ((hrq.trans hqp).trans h)) hz')))⟩

theorem Selects.product (he : Selects W j f R e)
    {b : SmallDivisible κ} (hx : U.value p x a) (ha : a ∈ level U.chart l.factorial p)
    (hy : U.value p y b) (hb : b ∈ level U.chart l.factorial p) :
    p ≤ (fib R ⊤).congruence.eq (e (x*y)) (e x * e y) := by
  refine by_pieces fun q hq hqp => ?_
  obtain ⟨r,hr,hrq,z,hz,hz'⟩ := hit W j f hx ha q hq hqp
  obtain ⟨s,hs,hsr,w,hw,hw'⟩ := hit W j f hy hb r hr (hrq.trans hqp)
  refine ⟨_,hs,hsr.trans hrq,joinEq (he _ s (z*w) ((trace _ _ _ _).mul_mem
    (trace_down hsr hz) hw) (mulEq (hsr.trans hz') hw')) ?_⟩
  rw [Prod.snd_mul,map_mul]
  exact flipEq (mulEq (hsr.trans (he _ _ _ hz hz')) (he _ _ _ hw hw'))

theorem Selects.central (he : Selects W j f R e) (z : Subgroup.center K.Point) :
    e z.val = pointHom R ⊤ (j z) :=
  ((fib R ⊤).eq_iff _ _).mp (he _ _ _ (trace_of_center z) (same _ _))

end IU1639.NamedGroup.Middle
