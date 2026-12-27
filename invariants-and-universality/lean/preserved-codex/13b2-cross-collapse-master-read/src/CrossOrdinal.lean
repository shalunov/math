import CrossHull
/-! The ordinal collapse keeps original ordinals and recursively collapses
all other objects. Below a countable coordinate neither collapse skips any index. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2500000
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU11121.Forcing IU11121.Extension
namespace IU13B2.Dyadic.Cross
variable {M V : ZFCModel.{0}}

inductive HC (M : ZFCModel.{0}) : M.obj → Prop
  | node (x) (small : Count M x) (children : ∀ y, M.mem y x → HC M y) : HC M x

namespace Elementary
variable (e : Elementary M V) (w : WellFounded V.mem)

noncomputable def ordinalImage (e : Elementary M V) (w : WellFounded V.mem) :
    M.obj → ZFSet.{0} := by
  classical
  exact (e.founded w).fix (C := fun _ => ZFSet.{0}) fun x prev =>
    if M.Ordinal x then collapse w (e.j x) else
      ZFSet.range (fun y : {y // M.mem y x} => prev y.val y.property)

theorem ordinal_fixed {x : M.obj} (h : M.Ordinal x) :
    e.ordinalImage w x = collapse w (e.j x) := by
  rw [ordinalImage,WellFounded.fix_eq,ite_eq_left h]

theorem collapse_hc {x : M.obj} (h : HC M x) :
    collapse w (e.j x) = collapse (e.founded w) x := by
  induction h with
  | node x c _ ih =>
    apply ZFSet.ext
    intro z
    rw [members,members]
    constructor
    · rintro ⟨t,ht,rfl⟩
      obtain ⟨y,hy,rfl⟩ := e.full w c t ht
      exact ⟨_,hy,(ih _ hy).symm⟩
    · rintro ⟨y,hy,rfl⟩
      exact ⟨_,(e.mem _ _).mpr hy,ih _ hy⟩

theorem agree_hc {x : M.obj} (h : HC M x) :
    e.ordinalImage w x = collapse (e.founded w) x := by
  induction h with
  | node x c k ih =>
    by_cases o : M.Ordinal x
    · exact (e.ordinal_fixed w o).trans (e.collapse_hc w (.node _ c k))
    rw [ordinalImage,WellFounded.fix_eq,ite_eq_right o]
    apply ZFSet.ext
    intro z
    rw [ZFSet.mem_range,members]
    constructor
    · rintro ⟨y,rfl⟩
      exact ⟨_,y.property,(ih _ y.property).symm⟩
    · rintro ⟨y,hy,rfl⟩
      exact ⟨⟨y,hy⟩,ih y hy⟩
end Elementary

theorem hc_sub {a x : M.obj} (h : HC M a) (s : M.sub x a) : HC M x := by
  cases h with
  | node _ c k => exact .node _ (trans (sub_bound s) c) (fun _ h => k _ (s _ h))

theorem hc_transitive (w : WellFounded M.mem) {a : M.obj} (c : Count M a)
    (u : M.Ordinal a) : HC M a := by
  induction a using w.induction with
  | _ a ih =>
    refine .node _ c ?_
    intro y hy
    have s := u.1 _ hy
    exact ih y hy (trans (sub_bound s) c) ⟨u.2.1 _ hy,fun _ h => u.2.1 _ (s _ h),
      fun _ _ h k => u.2.2 _ _ (s _ h) (s _ k)⟩

theorem hc_real (w : WellFounded M.mem) {x : M.obj} (h : M.mem x (C M)) : HC M x :=
  hc_sub (hc_transitive w (M.refl_bound _) M.omega_ord) ((M.laws.power_spec _ _).mp h)

theorem coordinates (e : Elementary M V) (w : WellFounded V.mem)
    {a : M.obj} (c : Count M a) (o : M.Ordinal a) :
    e.ordinalImage w a = collapse (e.founded w) a ∧
    ∀ z, V.mem z (e.j a) → ∃ i, M.mem i a ∧ e.j i = z ∧
      e.ordinalImage w i = collapse (e.founded w) i ∧ collapse w z = collapse (e.founded w) i := by
  have h := hc_transitive (e.founded w) c o
  refine ⟨e.agree_hc w h,?_⟩
  intro z hz
  obtain ⟨i,hi,rfl⟩ := e.full w c z hz
  have t := hc_sub h (o.1 _ hi)
  exact ⟨i,hi,rfl,e.agree_hc w t,e.collapse_hc w t⟩

end IU13B2.Dyadic.Cross
