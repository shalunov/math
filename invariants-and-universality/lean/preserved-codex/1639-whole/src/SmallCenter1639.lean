import GlueRoster1639

/-! The centre of the pairing construction is fixed before the guest.
Its ordinary set of sections may have size θ. Internally it has κ labels. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
noncomputable section
open Cardinal IU.Root.Packing IU.Root.Ch17.JointGroups IU.Root.Ch17.JointGroups.Boundary
open scoped commutatorElement
open EastonBV EastonBV.Name IU1632 EastonGround IU.Model1636
namespace IU1639.NamedGroup.Successive
open Middle
variable {B : Type} [CompleteBooleanAlgebra B] {p q r : B} {κ μ : Cardinal.{0}}
variable {C : Type} [CommGroup C] {G H : Type} [Group G] [Group H]
    {m n : ℕ}

theorem net_sequences (s : Streams K B) (L : Fiber μ B) (hl : L.p = ⊤)
    (h : Net K L.congruence) : Net K (tails L.congruence) := by
  let : Nonempty (Slot K) := ⟨zeroSlot second_regular.aleph0_le⟩
  obtain ⟨d,hd⟩ := s
  obtain ⟨v,hv⟩ := h
  choose z hz using fun i n => mix_index hl (d i n) v
  refine ⟨z,fun x => ?_⟩
  choose a ha using fun n => Index.select (fun i => L.congruence.eq (x n) (v i)) (hv (x n))
  refine (hd a).trans (iSup_mono fun i => tail_intro (N := 0) fun n _ => ?_)
  apply iInf_le_of_le n
  exact iSup_le fun j => joinEq ((le_inf le_top inf_le_left).trans (ha n j))
    (flipEq (inf_le_right.trans (hz i n j)))

theorem point_size (h : GCH.{0}) (hs : #B ≤ Theta) (L : Fiber K B) :
    #L.Point ≤ Theta := by
  have hi : Function.Injective (fun x : L.Point => x.val) := fun _ _ e => Fiber.Point.ext (fun i => (congrFun e i).le)
  apply (mk_le_of_injective hi).trans
  rw [mk_arrow,lift_id,lift_id,show #(Slot K) = K from mk_ord_toType _]
  exact (power_le_power_right hs).trans (parameters h).power.le

structure Core (B C : Type) [CompleteBooleanAlgebra B] [CommGroup C] where
  D : EqValue B C
  size : #C ≤ Theta
  net : Net K D
  root : ∀ x : C, ∀ n : ℕ, n ≠ 0 → ∃ y : C, y^n=x
  mix : ∀ (a : Index B (Slot K)) (t : Slot K → C), ∃ z, ∀ i, a.piece i ≤ D.eq z (t i)
  clip : ∀ (x : C) (d e : ℕ), ∃ y, y^d = 1 ∧ y^e = 1 ∧
    ∀ p z, p ≤ D.eq x z → z^d = 1 → z^e = 1 → p ≤ D.eq y z
  receive : ∀ (G : Type) [Group G] (E : EqValue B G), Net K E →
    (∀ x y : G, x*y=y*x) → ∃ f : G →* C, ∀ x y, D.eq (f x) (f y) = E.eq x y

theorem cut_powers (L : Fiber K B) (x : L.Point) (d e : ℕ) :
    ∃ y : L.Point, y^d = 1 ∧ y^e = 1 ∧ ∀ p z, p ≤ L.congruence.eq x z →
      z^d = 1 → z^e = 1 → p ≤ L.congruence.eq y z := by
  let D := L.congruence
  let w := D.eq (x^d) 1 ⊓ D.eq (x^e) 1
  obtain ⟨y,hy,hy'⟩ := Middle.cut L w x
  have hp (k : ℕ) (hw : w ≤ D.eq (x^k) 1) : y^k = 1 := by
    apply (L.eq_iff _ _).mp
    apply merge (a := w)
    · exact joinEq (by rw [← project_eq,map_pow,map_pow,(project_eq w D _ _).mpr hy]) hw
    rw [← project_eq,map_pow,(project_eq wᶜ D _ _).mpr hy',map_one,one_pow]
  refine ⟨y,hp d inf_le_left,hp e inf_le_right,fun b z he hd hk => ?_⟩
  have hpow (l : ℕ) (hl : z^l=1) : b ≤ D.eq (x^l) 1 := by
    rw [← project_eq,map_pow,(project_eq b D _ _).mpr he,← map_pow,hl]
  exact joinEq ((le_inf (hpow _ hd) (hpow _ hk)).trans hy) he

open Abelian in
theorem core_exists (h : GCH.{0}) (hs : #B ≤ Theta) :
    ∃ (C : Type) (_ : CommGroup C), Nonempty (Core B C) := by
  let s := toOrdinalSlots (a := K) (X := Target K 0)
    ((mk_subtype_le _).trans_eq (smallDivisible_card second_regular.aleph0_le))
  let L := sheet B s
  let : CommGroup L.Point := { (inferInstance : Group L.Point) with mul_comm := sheet_comm }
  refine ⟨L.Point,inferInstance,⟨⟨L.congruence,point_size h hs L,net_points L,
    sheet_root,mix_index rfl,cut_powers L,?_⟩⟩⟩
  intro G _ E hG hc
  obtain ⟨S,hS,hs⟩ := small_closure second_regular.aleph0_le hG
  let U := Roster.make (pullEq E S.subtype) hS
  have hc' (a b : S) : ⊤ ≤ U.D.eq (a*b) (b*a) := by
    rw [show a*b=b*a from Subtype.ext (hc a.val b.val)]
    exact same _ _
  obtain ⟨F,hF⟩ := embed (fib U ⊤) (commute_pt U hc') (fun _ => pow_zero _) s
  obtain ⟨f,hf⟩ := Fiber.lift_map (K := fib U ⊤) (L := L) rfl hF
  apply extend_dense rfl S hs (f.comp (pointHom U ⊤))
  intro a b
  have hi (p : B) : p ≤ E.eq a.val b.val ↔ p ≤ L.equal (f (pt U ⊤ a)) (f (pt U ⊤ b)) :=
    (pt_iff U le_top a b).symm.trans (hf _ _ _ le_top)
  exact le_antisymm ((hi _).mpr le_rfl) ((hi _).mp le_rfl)

end IU1639.NamedGroup.Successive
