import Matrix1639

/-! Cyclic sums with clipped values handle all small matrices killed in each coordinate. Zero degrees give infinite cyclic coordinates. -/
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
variable {A : Type u} [AddCommGroup A] {I : Type u}
open scoped DirectSum

theorem handles_exists (hk : ℵ₀ ≤ κ) (h : HypothesisA κ) (hs : #C ≤ κ) (n : ℕ) :
    ∃ (L : Type u) (_ : AddCommGroup L) (t : L →+ L →+ Additive C),
      #L ≤ κ ∧ (∀ x : L, n • x = 0) ∧ Handles κ n t := by
  classical
  obtain ⟨F,hF⟩ := universal h hs
  let J := Slot κ × ℕ
  let m (i : J) := Nat.gcd i.2 n
  let v (i j : J) := Additive.ofMul (F i.1 j.1)
  let L := ⨁ i, IntCyclic (m i)
  let e (i : J) : L := DirectSum.of (fun i => IntCyclic (m i)) i (intCyclicOne (m i))
  have he (i : J) : m i • e i = 0 := by
    have hh := intCyclicOne_annihilated (m i)
    rw [natCast_zsmul] at hh
    unfold e
    rw [← map_nsmul,hh,map_zero]
  have hj : #J ≤ κ := by
    unfold J Slot
    rw [mk_prod,lift_uzero,mk_ord_toType,mk_nat,lift_aleph0]
    exact (mul_le_mul' le_rfl hk).trans_eq (Cardinal.mul_eq_self hk)
  refine ⟨L,inferInstance,formsOnCyclicSums m m v,cyclicSum_card_le m hk hj,
    cyclic_killed n m (fun _ => Nat.gcd_dvd_right _ _),?_⟩
  intro I hi d hd M hM
  obtain ⟨r,c,hr⟩ := hF I hi (fun i j => (M i j).toMul)
  have hv (i j) : v (r i,d i) (c j,d j) = M i j := congrArg Additive.ofMul (hr i j)
  have hm (i) (x : Slot κ) : m (x,d i) = d i := Nat.gcd_eq_left (hd i)
  refine ⟨fun i => e (r i,d i),fun j => e (c j,d j),fun i => ?_,fun i j => ?_⟩
  · exact ⟨by simpa only [hm] using he (r i,d i),by simpa only [hm] using he (c i,d i)⟩
  unfold e
  rw [formsOnCyclicSums_generator,hm,hm,hv,clippedValue,natCast_zsmul,natCast_zsmul,
    ite_eq_left (hM i j)]

end IU1639.NamedGroup.Middle
