import ThinBasis1639

/-! Named matrices on small cyclic sums. The centre color is clipped
on its Boolean support before the ordinary cyclic forms are constructed. -/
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

variable {I A P : Type} [AddCommGroup A] [Preorder P]
abbrev Tag := Slot K
abbrev Choice := Tag × Tag

def squareIndex (a b : Index B Tag) : Index B Choice where
  piece z := a.piece z.1 ⊓ b.piece z.2
  total := by
    apply top_unique
    refine split_join a.total.ge fun i _ _ hi =>
      split_join (le_top.trans b.total.ge) fun j _ hj he => ?_
    exact le_iSup_of_le (i,j) (le_inf (hj.trans hi) he)
  apart := by
    intro x y hn
    by_cases hx : x.1 = y.1
    · exact (b.apart (show x.2 ≠ y.2 from fun e => hn (Prod.ext hx e))).mono
        inf_le_right inf_le_right
    exact (a.apart hx).mono inf_le_left inf_le_left

def ColorDecoder (D : EqValue B C) (F : Tag → Tag → C) : Prop :=
  ∀ I : Type, #I ≤ K → ∀ M : I → I → C, ∃ u : I → Index B Choice,
    ∀ i j a b, (u i).piece a ⊓ (u j).piece b ≤ D.eq (F a.1 b.2) (M i j)

theorem center_decoder (Z : Core (PosetRO P) C) (h : ColorSquare P Tag Tag) :
    ∃ F, ColorDecoder Z.D F := by
  classical
  let : Nonempty Tag := ⟨zeroSlot second_regular.aleph0_le⟩
  obtain ⟨v,hv⟩ := Z.net
  obtain ⟨H,hH⟩ := h
  choose F hF using fun i j => Z.mix (H i j) v
  refine ⟨F,fun I hi M => ?_⟩
  let s := toOrdinalSlots hi
  let t := s.prodMap s
  let E := Function.extend t (fun z => M z.1 z.2) (fun _ => 1)
  choose T ht using fun x y =>
    Index.select (fun i => Z.D.eq (E (x,y)) (v i)) (hv (E (x,y)))
  obtain ⟨f,g,hfg⟩ := hH T
  refine ⟨fun i => squareIndex (f (s i)) (g (s i)),fun i j a b => ?_⟩
  apply split_at (T (s i) (s j))
  intro z
  have he : E (s i,s j) = M i j := t.injective.extend_apply _ _ (i,j)
  have hz := (top_inf_eq _).ge.trans (ht (s i) (s j) z)
  rw [he] at hz
  refine joinEq (y := v z) ?_ (flipEq (inf_le_right.trans hz))
  exact (inf_le_inf_right _ (le_inf (inf_le_left.trans inf_le_left)
    (inf_le_right.trans inf_le_right))).trans ((hfg _ _ _ _ _).trans (hF _ _ _))

def LocalHandles (D : EqValue B C) (n : ℕ) (t : A →+ A →+ Additive C) : Prop :=
  ∀ I : Type, #I ≤ K → ∀ d : I → ℕ, (∀ i, d i ∣ n) →
    ∀ M : I → I → Additive C, (∀ i j, d i • M i j = 0 ∧ d j • M i j = 0) →
    ∃ (u : I → Index B Choice) (r c : I → Choice → A),
      (∀ i a, d i • r i a = 0 ∧ d i • c i a = 0) ∧
      ∀ i j a b, (u i).piece a ⊓ (u j).piece b ≤
        D.eq (t (r i a) (c j b)).toMul (M i j).toMul

theorem add_zero_iff (z : Additive C) (d : ℕ) : d • z = 0 ↔ z.toMul^d = 1 := by
  rw [← toMul_nsmul,← toMul_zero,Additive.toMul.injective.eq_iff]

open scoped DirectSum in
theorem form_exists (Z : Core (PosetRO P) C) (h : ColorSquare P Tag Tag) (n : ℕ) :
    ∃ (A : Type) (_ : AddCommGroup A) (t : A →+ A →+ Additive C),
      #A ≤ K ∧ (∀ x : A, n • x = 0) ∧ LocalHandles Z.D n t := by
  classical
  obtain ⟨F,hF⟩ := center_decoder Z h
  let J := Tag × ℕ
  let m (i : J) := Nat.gcd i.2 n
  choose V hv hw he using fun i j : J => Z.clip (F i.1 j.1) (m i) (m j)
  let v (i j : J) := Additive.ofMul (V i j)
  let L := ⨁ i, IntCyclic (m i)
  let e (i : J) : L := DirectSum.of (fun i => IntCyclic (m i)) i (intCyclicOne (m i))
  have hkill (i : J) : m i • e i = 0 := by
    have hh := intCyclicOne_annihilated (m i)
    rw [natCast_zsmul] at hh
    unfold e
    rw [← map_nsmul,hh,map_zero]
  have hj : #J ≤ K := IU1635.prod_bound second_regular.aleph0_le (mk_ord_toType _).le
    (mk_nat.le.trans second_regular.aleph0_le)
  let t := formsOnCyclicSums m m v
  have eval (i j : J) : t (e i) (e j) = v i j := by
    have hz : m i • v i j = 0 ∧ m j • v i j = 0 :=
      ⟨(add_zero_iff _ _).mpr (hv i j),(add_zero_iff _ _).mpr (hw i j)⟩
    unfold t e
    rw [formsOnCyclicSums_generator,clippedValue,natCast_zsmul,natCast_zsmul,ite_eq_left hz]
  refine ⟨L,inferInstance,t,cyclicSum_card_le m second_regular.aleph0_le hj,
    cyclic_killed n m (fun _ => Nat.gcd_dvd_right _ _),?_⟩
  intro I hi d hd M hM
  obtain ⟨u,hu⟩ := hF I hi (fun i j => (M i j).toMul)
  have hm (i) (x : Tag) : m (x,d i) = d i := Nat.gcd_eq_left (hd i)
  refine ⟨u,fun i a => e (a.1,d i),fun i a => e (a.2,d i),fun i a => ?_,fun i j a b => ?_⟩
  · exact ⟨by simpa only [hm] using hkill (a.1,d i),by simpa only [hm] using hkill (a.2,d i)⟩
  rw [eval]
  exact he (a.1,d i) (b.2,d j) _ _ (hu i j a b)
    (by rw [hm];exact (add_zero_iff _ _).mp (hM i j).1)
    (by rw [hm];exact (add_zero_iff _ _).mp (hM i j).2)

end IU1639.NamedGroup.Successive
