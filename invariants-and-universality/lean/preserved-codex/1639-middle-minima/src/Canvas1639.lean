import Sheet1639

/-! Every small abelian Boolean presentation embeds in the same group of sections, with roots for all positive degrees. -/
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
open Abelian
variable {s : Target κ 0 ↪ Slot κ}

theorem sheet_comm (x y : (sheet B s).Point) : x*y=y*x := by
  apply ((sheet B s).eq_iff _ _).mp
  refine by_pieces fun p hp _ => ?_
  obtain ⟨q,hq,hqp,a,ha⟩ := sheet_cases x _ hp
  obtain ⟨r,hr,hrq,b,hb⟩ := sheet_cases y _ hq
  refine ⟨_,hr,hrq.trans hqp,joinEq (mulEq (hrq.trans ha) hb) ?_⟩
  rw [← map_mul,mul_comm,map_mul]
  exact flipEq (mulEq hb (hrq.trans ha))

theorem sheet_root (x : (sheet B s).Point) (n : ℕ) (hn : n ≠ 0) :
    ∃ y : (sheet B s).Point, y^n=x := by
  let D := (sheet B s).congruence
  obtain ⟨y,hy⟩ := pick (sheet B s) (fun p w => p ≤ D.eq (w ^ n) x)
    (fun h e => h.trans e)
  refine ⟨y,((sheet B s).eq_iff _ _).mp ?_⟩
  have h := hy _ le_rfl (by
    intro p hp _
    obtain ⟨q,hq,hqp,a,ha⟩ := sheet_cases x _ hp
    let b := Multiplicative.ofAdd (DivisibleBy.div a.toAdd (n : ℤ))
    have e : b^n=a := by
      apply Multiplicative.toAdd.injective
      rw [toAdd_pow]
      exact (natCast_zsmul _ _).symm.trans
        (DivisibleBy.div_cancel a.toAdd (Int.natCast_ne_zero.mpr hn))
    refine ⟨q,hq,hqp,constant B s b,?_⟩
    rw [← map_pow,e]
    exact flipEq ha)
  refine by_pieces fun _ hp he => ?_
  obtain ⟨q,hq,hqp,z,hz,heq⟩ := h _ hp he
  refine ⟨_,hq,hqp,joinEq (y := z^n) ?_ hz⟩
  rw [← project_eq,map_pow,map_pow,(project_eq q D _ _).mpr heq]

theorem canvas_exists (hk : ℵ₀ ≤ κ) (hc : #(Index B (Slot κ)) ≤ κ) :
    ∃ (X : Type u) (_ : CommGroup X), Nonempty (Canvas κ B X) := by
  let s := toOrdinalSlots (a := κ) (X := Target κ 0)
    ((mk_subtype_le _).trans_eq (smallDivisible_card hk))
  let L := sheet B s
  let : CommGroup L.Point := { (inferInstance : Group L.Point) with mul_comm := sheet_comm }
  refine ⟨L.Point,inferInstance,⟨⟨L.bounded hc,L.congruence,constant B s,sheet_read,
    sheet_cases,sheet_root,?_⟩⟩⟩
  intro G _ hG E h
  let U := Roster.make E hG
  obtain ⟨F,hF⟩ := embed (fib U ⊤) (commute_pt U h) (fun _ => pow_zero _) s
  obtain ⟨f,hf⟩ := Fiber.lift_map (K := fib U ⊤) (L := L) rfl hF
  refine ⟨f.comp (pointHom U ⊤),fun x y => ?_⟩
  have hi (p : B) : p ≤ E.eq x y ↔ p ≤ L.equal (f (pt U ⊤ x)) (f (pt U ⊤ y)) :=
    (pt_iff U le_top x y).symm.trans (hf _ _ _ le_top)
  exact le_antisymm ((hi _).mp le_rfl) ((hi _).mpr le_rfl)

end IU1639.NamedGroup.Middle
