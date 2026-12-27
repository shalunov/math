import LocalMatrices1639

/-! Lifts in the actual torsion slice. The host is the same for all
matrices and no element of the lift is added to its initial roster. -/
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
variable {C' : Type} [CommGroup C'] {T : Canvas μ B C'} {L : Fiber μ B}
  {hg : ClassTwo L.Point} {U : Projection T L.congruence hg} {l : ℕ}
  {A : Type} [AddCommGroup A] {t : A →+ A →+ Additive C} {h : ∀ x : A, m • x = 0}
open PairingGroup

def axisMap (J : Subgroup.center L.Point →* C) (hb : Bounds m n L.Point)
    (t : A →+ A →+ Additive C) (h : ∀ x : A, m • x = 0) :
    Subgroup.center L.Point →* Slice t h :=
  ((axis t).comp J).codRestrict _ (by
    intro z
    have hz : z^m=1 := Subtype.ext (hb.powers z.val)
    change m • Additive.ofMul (J z) = 0
    rw [← ofMul_pow,← map_pow,hz,map_one,ofMul_one])

theorem axis_agrees (Z : Core B C) {J : Subgroup.center L.Point →* C} (hj : Agrees Z.D J)
    (hb : Bounds m n L.Point) : Agrees (sliceEq Z.D t h) (axisMap J hb t h) := by
  intro x y
  change (pairValue Z.D t).eq (axis t (J x)) (axis t (J y)) = _
  rw [axis_eq,hj]

theorem axis_central (J : Subgroup.center L.Point →* C) (hb : Bounds m n L.Point)
    (z : Subgroup.center L.Point) : axisMap J hb t h z ∈ Subgroup.center (Slice t h) :=
  Subgroup.mem_center_iff.mpr fun x =>
    Subtype.ext (Subgroup.mem_center_iff.mp (axis_comm (t := t) (J z)) x.val)

theorem local_lifts (Z : Core B C) (J : Subgroup.center L.Point →* C)
    (W : U.Basis n l) (hs : #W.S ≤ K) (hb : Bounds m n L.Point)
    (hd : n ∣ m) (ht : LocalHandles Z.D n t) (h : ∀ x : A, m • x = 0) :
    ∃ (u : W.S → Index B Choice) (a : W.S → Choice → Slice t h),
    (∀ i j x y, (u i).piece x ⊓ (u j).piece y ≤ (sliceEq Z.D t h).eq
      ⁅a i x,a j y⁆ (axisMap J hb t h (W.mark i j))) ∧
    ∀ i x, (u i).piece x ≤ (sliceEq Z.D t h).eq
      (a i x ^ W.deg i) (axisMap J hb t h (topPower W i)) := by
  obtain ⟨u,r,c,hk,hz,hv⟩ := matrix Z J W hs ht
  choose b ho hr using corrected Z J W hb hd
  let a (i : W.S) (x : Choice) : PairingGroup t := ⟨r i x,c i x,Additive.ofMul (b i)⟩
  have ha (i x) : a i x ∈ Slice t h := by
    change m • Additive.ofMul (b i) = 0
    rw [← ofMul_pow,ho,ofMul_one]
  refine ⟨u,fun i x => ⟨a i x,ha i x⟩,fun i j x y => ?_,fun i x => ?_⟩
  · change _ ≤ pairEq Z.D t ⁅a i x,a j y⁆ (axis t (J (W.mark i j)))
    rw [commutator_coordinates]
    exact pair_intro rfl rfl (hv i j x y)
  change _ ≤ pairEq Z.D t (a i x ^ W.deg i) (axis t (J (topPower W i)))
  refine pair_intro ((pow_left _ _).trans (hk i x).1)
    ((pow_right _ _).trans (hk i x).2) ?_
  rw [pow_center,toMul_add,toMul_nsmul,toMul_nsmul]
  change _ ≤ Z.D.eq (b i ^ W.deg i * (t (r i x) (c i x)).toMul ^ (W.deg i).choose 2)
    (J (topPower W i))
  have e := power_eq (hz i x) ((W.deg i).choose 2)
  rw [one_pow] at e
  simpa only [hr,mul_one] using mulEq (same Z.D (b i ^ W.deg i)) e

theorem pt_exact (R : Roster μ B H) (a b : H) :
    (fib R ⊤).congruence.eq (pointHom R ⊤ a) (pointHom R ⊤ b) = R.D.eq a b :=
  le_antisymm ((pt_iff R le_top _ _).mp le_rfl) ((pt_iff R le_top _ _).mpr le_rfl)

theorem pt_central (R : Roster μ B H) {a : H} (ha : a ∈ Subgroup.center H) :
    pointHom R ⊤ a ∈ Subgroup.center (fib R ⊤).Point := by
  apply Subgroup.mem_center_iff.mpr
  intro x
  apply ((fib R ⊤).eq_iff _ _).mp
  refine cases_pt R x fun q _ b hb => ?_
  rw [← project_eq,map_mul,map_mul,(project_eq q _ _ _).mpr hb,
    ← map_mul,← map_mul,← map_mul,← map_mul,Subgroup.mem_center_iff.mp ha b]

theorem match_pieces {R : Roster μ B H} (hH : ClassTwo (fib R ⊤).Point)
    {j : Subgroup.center L.Point →* H} (hj : ∀ z, j z ∈ Subgroup.center H)
    (W : U.Basis n l) (u : W.S → Index B Choice) (a : W.S → Choice → H)
    (hc : ∀ i k x y, (u i).piece x ⊓ (u k).piece y ≤ R.D.eq
      ⁅a i x,a k y⁆ (j (W.mark i k)))
    (hp : ∀ i x, (u i).piece x ≤ R.D.eq (a i x ^ W.deg i) (j (topPower W i))) :
    ∃ f, Matches W ((pointHom R ⊤).comp j) f := by
  let e := pointHom R ⊤
  choose f hf using fun i => mix_index (L := fib R ⊤) rfl (u i) (fun x => e (a i x))
  refine ⟨f,hH,fun z => pt_central R (hj z),
    fun i k => ⟨W.mark i k,Prod.ext rfl ?_⟩,
    fun i => ⟨topPower W i,Prod.ext rfl ?_⟩⟩
  · change e (j (W.mark i k)) = ⁅f i,f k⁆
    symm
    apply ((fib R ⊤).eq_iff _ _).mp
    apply split_at (u i)
    intro x
    apply split_at (u k)
    intro y
    refine joinEq (commEq ((inf_le_left.trans inf_le_right).trans (hf i x))
      (inf_le_right.trans (hf k y))) ?_
    rw [← map_commutatorElement]
    exact (le_inf (inf_le_left.trans inf_le_right) inf_le_right).trans
      ((hc i k x y).trans_eq (pt_exact R _ _).symm)
  change e (j (topPower W i)) = f i ^ W.deg i
  symm
  apply ((fib R ⊤).eq_iff _ _).mp
  apply split_at (u i)
  intro x
  refine joinEq (power_eq (inf_le_right.trans (hf i x)) _) ?_
  rw [← map_pow]
  exact inf_le_right.trans ((hp i x).trans_eq (pt_exact R _ _).symm)

end IU1639.NamedGroup.Successive
