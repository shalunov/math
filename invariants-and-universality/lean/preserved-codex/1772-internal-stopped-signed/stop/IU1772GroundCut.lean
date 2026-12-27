import IU1772Update
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 2600000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native
open IUActualGroundForcing ZFSet
variable {M D U A R L V T E J H K i x y z p q r : ZFSet.{u}}

/-! Restriction to any ground index set. The pullback of a dense set
in M belongs to M. In particular this works separately on each side
of a cut, without an assertion about dense sets new in M[head]. -/

section
variable {B : Type (u+1)} {c : Env M B} {h a f g : B → ZFSet.{u}} (W : Space M)
include W

def partTest (hh : Slot c h) (hu : Slot c a) (hp : Slot c f) (hq : Slot c g) :
    Test c (fun v => g v = part (h v) (a v) (f v)) := by
  apply ((subTest W hq hp).and (Test.every W hp
    ((Test.mem Slot.new hq.up).iff (Test.prod W hh.up hu.up Slot.new)))).iff_of
  intro v _
  dsimp only
  constructor
  · rintro ⟨sub,k⟩
    apply ZFSet.ext
    intro z
    rw [part,mem_inter]
    exact ⟨fun e => ⟨sub e,(k z (sub e)).mp e⟩,fun e => (k z e.1).mpr e.2⟩
  · intro eq
    rw [eq]
    exact ⟨fun _ e => (mem_inter.mp e).1,fun _ e => mem_inter.trans (and_iff_right e)⟩

end

namespace Bank
variable (b : Bank M D U A R)
include b

def project (hh : H ∈ M) (hs : H ⊆ D) (p : b.forcing.Conditions) :
    (b.left hh hs).Conditions :=
  ⟨_,graph_iff.mpr ((graph_iff.mp p.property).part_mem b.space b.res hh hs)⟩

theorem project_code (hh : H ∈ M) (hs : H ⊆ D) :
    let F := pairSep (fun p q => q = part H U p) b.forcing.carrier (b.left hh hs).carrier
    F ∈ M ∧ IsFunc b.forcing.carrier (b.left hh hs).carrier F ∧
    ∀ p : b.forcing.Conditions, ∀ q, pair p.val q ∈ F ↔ q = (b.project hh hs p).val := by
  intro F
  have v := two hh b.res
  have e (p : b.forcing.Conditions) (q : ZFSet.{u}) :
      pair p.val q ∈ F ↔ q = (b.project hh hs p).val := by
    refine rel_pair.trans ⟨fun h => h.2.2,?_⟩
    rintro rfl
    exact ⟨p.property,(b.project hh hs p).property,rfl⟩
  refine ⟨relation b.space b.graphs_mem (b.left hh hs).carrier_mem v _
    (partTest b.space (parameter v 0).up.up (parameter v 1).up.up Slot.new.up Slot.new),
    ⟨rel_sub,?_⟩,e⟩
  intro p hp
  exact ⟨_,(e ⟨p,hp⟩ _).mpr rfl,fun q k => (e ⟨p,hp⟩ q).mp k⟩

theorem project_mono (hh : H ∈ M) (hs : H ⊆ D)
    {p q : b.forcing.Conditions} (h : b.forcing.le p q) :
    (b.left hh hs).le (b.project hh hs p) (b.project hh hs q) :=
  rel_pair.mpr ⟨(b.project hh hs p).property,(b.project hh hs q).property,
    (b.order_read.mp h).2.2.restrict hs⟩

/-- Replace the head by an arbitrary condition there, leaving the rest fixed. -/
theorem replace_cut (hh : H ∈ M) (hs : H ⊆ D) (p : b.forcing.Conditions)
    (q : (b.left hh hs).Conditions) :
    ∃ r : b.forcing.Conditions, r.val = q.val ∪ part (D \ H) U p.val ∧
      b.project hh hs r = q ∧
      (b.forcing.le r p ↔ (b.left hh hs).le q (b.project hh hs p)) ∧
      (b.forcing.le p r ↔ (b.left hh hs).le (b.project hh hs p) q) := by
  let E := b.factor hh hs
  let x : Node b.forcing := ⟨p⟩
  let y : Node (b.left hh hs) := ⟨q⟩
  let z := E.symm (y,(E x).2)
  have eq : E z = (y,(E x).2) := E.apply_symm_apply _
  refine ⟨z.cond,rfl,congrArg (fun t => t.1.cond) eq,?_,?_⟩
  · change z ≤ x ↔ y ≤ (E x).1
    rw [← E.le_iff_le,eq]
    exact and_iff_left le_rfl
  · change x ≤ z ↔ (E x).1 ≤ y
    rw [← E.le_iff_le,eq]
    exact and_iff_left le_rfl

theorem project_generic (hh : H ∈ M) (hs : H ⊆ D)
    {G : Set b.forcing.Conditions} (hG : Generic b.forcing G) :
    Generic (b.left hh hs) (b.project hh hs '' G) := by
  refine ⟨hG.nonempty.image _,?_,?_,?_⟩
  · rintro _ _ ⟨p,hp,rfl⟩ ⟨q,hq,rfl⟩
    obtain ⟨r,hr,h,k⟩ := hG.directed hp hq
    exact ⟨_,⟨r,hr,rfl⟩,b.project_mono hh hs h,b.project_mono hh hs k⟩
  · rintro _ x ⟨p,hp,rfl⟩ h
    obtain ⟨r,_,eq,_,up⟩ := b.replace_cut hh hs p x
    exact ⟨r,hG.upward hp (up.mpr h),eq⟩
  · intro X hm _ dense
    have v := (two hh b.res).cons hm
    obtain ⟨Y,hy,e⟩ := select b.space b.graphs_mem v (Test.someIn b.space (parameter v 0)
      (partTest b.space (parameter v 1).up (parameter v 2).up input.up Slot.new))
    have k (p : b.forcing.Conditions) : p.val ∈ Y ↔ (b.project hh hs p).val ∈ X := by
      rw [e]
      change p.val ∈ graphs M D U A ∧ (∃ a ∈ X, a = part H U p.val) ↔ part H U p.val ∈ X
      exact ⟨fun ⟨_,_,h,eq⟩ => eq ▸ h,fun h => ⟨p.property,_,h,rfl⟩⟩
    have d (p : b.forcing.Conditions) : ∃ q, b.forcing.le q p ∧ q.val ∈ Y := by
      obtain ⟨x,hx,h⟩ := dense (b.project hh hs p)
      obtain ⟨r,_,eq,down,_⟩ := b.replace_cut hh hs p x
      exact ⟨r,down.mpr hx,(k _).mpr (by rw [eq]; exact h)⟩
    obtain ⟨p,hp,h⟩ := hG.meets hy (fun _ t => ((e _).mp t).1) d
    exact ⟨_,⟨p,hp,rfl⟩,(k p).mp h⟩

end Bank

end MixedBV.Ground.Relative.Native
end
