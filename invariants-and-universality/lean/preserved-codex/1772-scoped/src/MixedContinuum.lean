import MixedCut

/-! The full continuum calculation over the ground product. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
noncomputable section
universe u
namespace MixedNames
open Set Cardinal Order EastonGround SparseSpectrum MixedSupport

variable {κ θ : Cardinal.{u}} (hκ : κ.IsSingular)
  (A : GroundScale κ θ) (Q : Index κ → Type u) [∀ i, Preorder (Q i)]
  (D : ∀ i, Q i → Prop)
  (hdense : ∀ i x, ∃ q : Subtype (D i), q.val ≤ x)
  (hclosed : ∀ i, ClosedBelow (A.ν i) (Subtype (D i)))
  (hsize : ∀ i, #(Q i) = succ (succ (A.ν i)))
  (gch : ∀ c : Cardinal.{u}, ℵ₀ ≤ c → (2 : Cardinal) ^ c = succ c)
  (hcc : ∀ i, DeltaCount.ChainCondition (succ (succ (A.ν i))) (@SparseNames.Compatible (Q i) _))
local notation "P" => Full Q

theorem cc_iso {U V : Type u} [Preorder U] [Preorder V] {m : Cardinal.{u}}
    (e : U ≃o V) (h : DeltaCount.ChainCondition m (@SparseNames.Compatible V _)) :
    DeltaCount.ChainCondition m (@SparseNames.Compatible U _) := by
  apply DeltaCount.cc_of_stage
  intro f
  obtain ⟨i,j,hij,r,hr,hr'⟩ := DeltaCount.stage_of_cc h
    (fun x => ⟨x,le_rfl,le_rfl⟩) (e ∘ f)
  exact ⟨i,j,hij,e.symm r,(e.symm.monotone hr).trans_eq (e.symm_apply_apply _),
    (e.symm.monotone hr').trans_eq (e.symm_apply_apply _)⟩

omit [∀ i, Preorder (Q i)] in
theorem inhabited_blocks (hs : ∀ i, #(Q i) = succ (succ (A.ν i))) : ∀ i, Nonempty (Q i) := by
  intro i
  apply mk_ne_zero_iff.1
  rw [hs]
  exact (bot_le.trans_lt (lt_succ _)).ne'

include hκ hdense hclosed hsize gch hcc

/-- With a final site, use its actual chain condition. At a bounded
limit the earlier product fits inside r itself. -/
theorem cover_bounded {r : Cardinal.{u}} (hr : ℵ₀ ≤ r) (hrκ : r < κ)
    (hne : ∀ j, A.ν j ≠ r)
    (bound : ∃ d < r, ∀ j, A.ν j < r → A.ν j ≤ d) :
    Cover P r.ord.ToType (succ r) := by
  classical
  let := inhabited_blocks A Q hsize
  obtain ⟨d,hd,hbound⟩ := bound
  have hExists := A.cofinal r hrκ
  let i := wellFounded_lt.min (fun j => r < A.ν j) hExists
  have hi : r < A.ν i := wellFounded_lt.prop_min hExists
  have hbefore (j : Iio i) : A.ν j < r := by
    apply lt_of_le_of_ne _ (hne j)
    exact le_of_not_gt fun h => (wellFounded_lt.not_lt_min {k | r < A.ν k}
      (show j.val ∈ {k | r < A.ν k} from h)) (show j.val < i from j.property)
  by_cases hm : ∃ j : Iio i, ∀ k : Iio i, k ≤ j
  · obtain ⟨j,hj⟩ := hm
    let e := splitHeadAtMax Q i j hj
    have hp := (A.product_bounds hκ Q hsize gch).1 j
    have he := succ_le_succ (succ_le_of_lt (hbefore j))
    apply cover_cut hκ A Q D hdense hclosed hsize gch hr i hi (mk_ord_toType r).le
    · rw [Cardinal.mk_congr e.toEquiv,mk_prod,lift_id,lift_id,hsize]
      have hsmall := (hp.trans (hbefore j)).trans (lt_succ _)
      exact (mul_le_mul' hsmall.le he).trans_eq (Cardinal.mul_eq_self (hr.trans (lt_succ _).le))
    · apply cc_iso e
      exact SparseNames.cc_mono (DeltaCount.small_factor_product_cc
        (isRegular_succ ((A.regular j).aleph0_le.trans (lt_succ _).le))
        (hp.trans ((lt_succ _).trans (lt_succ _))) (hcc j)) he
  have hp : #((j : Iio i) → Q j) ≤ r := by
    by_cases hu : Nonempty (Iio i)
    · obtain ⟨a⟩ := hu
      have ha := hbound a (hbefore a)
      have hw : #(Iio i) ≤ d :=
        (mk_set_le _).trans ((mk_ord_toType _).trans_le ((A.width a).le.trans ha))
      have hω := (A.regular a).aleph0_le.trans ha
      refine (card_pi_le_succ (fun j : Iio i => Q j) hω (gch d hω) hw ?_).trans
        (succ_le_of_lt hd)
      intro j
      obtain ⟨k,hk⟩ : ∃ k : Iio i, j < k := by
        by_contra! bad
        exact hm ⟨j,bad⟩
      rw [hsize]
      exact (spacing_all_lt wellFounded_lt A.spacing (show j.val < k.val from hk)).le.trans
        (hbound k (hbefore k))
    · have : IsEmpty (Iio i) := not_nonempty_iff.mp hu
      exact (Cardinal.mk_eq_one _).trans_le (one_lt_aleph0.le.trans hr)
  exact cover_cut hκ A Q D hdense hclosed hsize gch hr i hi (mk_ord_toType r).le
    (hp.trans (lt_succ _).le) (SparseNames.cc_of_card_lt (hp.trans_lt (lt_succ _)))

theorem cover_tau (j : Index κ) :
    Cover P (succ (A.ν j)).ord.ToType (succ (succ (A.ν j))) :=
  cover_bounded hκ A Q D hdense hclosed hsize gch hcc
    ((A.regular j).aleph0_le.trans (lt_succ _).le)
    (hκ.isSuccLimit.succ_lt (A.below j)) (A.no_consecutive j)
    ⟨A.ν j,lt_succ _,fun _ h => lt_succ_iff.mp h⟩

/-- Includes every nonzero limit of the chosen sites and in particular
the final singular λ. The simultaneous trace indices form one ground tuple. -/
theorem cover_accumulation {r : Cardinal.{u}} (hr : ℵ₀ ≤ r)
    (hacc : ∀ d < r, ∃ i, A.ν i < r ∧ d < A.ν i) :
    Cover P r.ord.ToType (succ r) := by
  classical
  let J := {i // A.ν i < r}
  have hw : #J ≤ κ.ord.cof := (mk_subtype_le _).trans_eq (mk_ord_toType _)
  obtain ⟨a,ha,_⟩ := hacc 0 (aleph0_pos.trans_le hr)
  have hs : #J ≤ r := hw.trans ((A.width a).trans ha).le
  let τ (j : J) := succ (A.ν j)
  have hτ (j : J) : τ j < r := by
    obtain ⟨i,hi,hji⟩ := hacc (A.ν j) j.property
    have hlt : j.val < i := by
      rcases lt_trichotomy j.val i with h | h | h
      · exact h
      · exact (hji.ne (congrArg A.ν h)).elim
      · exact (hji.not_ge ((lt_succ _).trans ((lt_succ _).trans
          (spacing_all_lt wellFounded_lt A.spacing h))).le).elim
    exact ((lt_succ _).trans (spacing_all_lt wellFounded_lt A.spacing hlt)).trans hi
  let Y (j : J) := (τ j).ord.ToType
  let f (j : J) (x : Y j) : r.ord.ToType :=
    Ordinal.ToType.mk ⟨x.toOrd.val,x.toOrd.property.trans (ord_strictMono (hτ j))⟩
  have hit (x : r.ord.ToType) : ∃ j y, f j y = x := by
    obtain ⟨i,hi,hx⟩ := hacc x.toOrd.val.card (lt_ord.mp x.toOrd.property)
    let j : J := ⟨i,hi⟩
    have h : x.toOrd.val < (τ j).ord := lt_ord.mpr (hx.trans (lt_succ _))
    refine ⟨j,Ordinal.ToType.mk ⟨x.toOrd.val,h⟩,?_⟩
    simp only [f,Ordinal.ToType.toOrd,OrderIso.symm_apply_apply,Subtype.coe_eta,
      OrderIso.apply_symm_apply]
  exact cover_union A Q D hdense hclosed gch hr hw hs Y f hit
    (fun j => succ (τ j)) (fun j => succ_le_of_lt (hτ j))
    (fun j => cover_tau hκ A Q D hdense hclosed hsize gch hcc j)

theorem cover_off {r : Cardinal.{u}} (hr : ℵ₀ ≤ r) (hoff : ∀ j, A.ν j ≠ r) :
    Cover P r.ord.ToType (succ r) := by
  by_cases htop : κ < r
  · have hs := (A.product_bounds hκ Q hsize gch).2.2.trans (succ_le_of_lt htop)
    exact ⟨r.ord.ToType → PosetRO P, nice_count hr (gch r hr) (hs.trans (lt_succ _).le)
      (SparseNames.cc_of_card_lt (hs.trans_lt (lt_succ _))) (mk_ord_toType r).le,
      id,fun G p => ⟨p,le_rfl,G,fun _ _ _ => Iff.rfl⟩⟩
  by_cases hac : ∀ d < r, ∃ i, A.ν i < r ∧ d < A.ν i
  · exact cover_accumulation hκ A Q D hdense hclosed hsize gch hcc hr hac
  push Not at hac
  have hlt : r < κ := by
    refine lt_of_le_of_ne (le_of_not_gt htop) ?_
    rintro rfl
    obtain ⟨d,hd,h⟩ := hac
    obtain ⟨j,hj⟩ := A.cofinal d hd
    exact hj.not_ge (h j (A.below j))
  exact cover_bounded hκ A Q D hdense hclosed hsize gch hcc hr hlt hoff hac

/-- The local asymmetry consists only of actual distinct subsets supplied
by the isolated coordinate. No global upper or lower bound is assumed. -/
theorem full_product_continuum
    (hnew : ∀ i, Separated (Q i) (A.ν i).ord.ToType (succ (succ (A.ν i)))) :
    (∀ i, Cover P (A.ν i).ord.ToType (succ (succ (A.ν i))) ∧
      Separated P (A.ν i).ord.ToType (succ (succ (A.ν i)))) ∧
    (∀ r : Cardinal.{u}, ℵ₀ ≤ r → (∀ i, A.ν i ≠ r) →
      Cover P r.ord.ToType (succ r) ∧ Separated P r.ord.ToType (succ r)) := by
  let := inhabited_blocks A Q hsize
  constructor
  · intro i
    have hi := cover_tau hκ A Q D hdense hclosed hsize gch hcc i
    refine ⟨cover_restrict hi (by rw [mk_ord_toType,mk_ord_toType]; exact (lt_succ _).le),?_⟩
    let π := coordinate Q i
    obtain ⟨F,hF⟩ := hnew i
    refine ⟨fun a x => π.pull (F a x),fun a b h p => ?_⟩
    obtain ⟨s,hs,x,hx⟩ := hF a b h (π.read p)
    obtain ⟨q,hq,he⟩ := π.lift p s hs
    exact ⟨q,hq,x,by rw [π.read_condition,π.read_condition,he]; exact hx⟩
  · intro r hr hoff
    exact ⟨cover_off hκ A Q D hdense hclosed hsize gch hcc hr hoff,
      separated_ground _ (by rw [mk_ord_toType,gch r hr])⟩
end MixedNames
