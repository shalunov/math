module
public import Steiner.Cramer
public import Steiner.BuildFrame

@[expose] public section

open scoped RealInnerProductSpace
namespace Steiner
noncomputable section

open Density

/-- Scalar triple product of the three edge vectors issuing from vertex 0. -/
def orientedVolume (v : I → V) :=
  det (v 1 - v 0).ofLp (v 2 - v 0).ofLp (v 3 - v 0).ofLp

namespace Raw

def perp (a b : V) := WithLp.toLp 2 (cross a.ofLp b.ofLp)

lemma perp_dot (a b c : V) : ⟪perp a b,c⟫ = det c.ofLp a.ofLp b.ofLp := by
  rw [real_inner_comm,ip]
  rfl

lemma cyclic (a b c : V) :
    det a.ofLp b.ofLp c.ofLp = det b.ofLp c.ofLp a.ofLp := by
  simp [det,mul3,cross]; ring

lemma same (a b : V) : ⟪perp a b,a⟫ = 0 ∧ ⟪perp a b,b⟫ = 0 := by
  rw [perp_dot,perp_dot]; simp [det,mul3,cross]; constructor <;> ring

lemma recover (a b c x : V) :
    ⟪perp b c,x⟫ • a + ⟪perp c a,x⟫ • b + ⟪perp a b,x⟫ • c =
    det a.ofLp b.ofLp c.ofLp • x := by
  simp only [perp_dot]
  apply PiLp.ext
  intro i
  fin_cases i <;> simp [det,mul3,cross] <;> ring

variable (v : I → V)

def coeff (i : I) : V :=
  let a := v 1 - v 0
  let b := v 2 - v 0
  let c := v 3 - v 0
  (orientedVolume v)⁻¹ • ![-(perp b c + perp c a + perp a b),perp b c,perp c a,perp a b] i

def bary (x : V) (i : I) : ℝ := (if i = 0 then 1 else 0) + ⟪coeff v i,x - v 0⟫

lemma sum_bary (x : V) : ∑ i, bary v x i = 1 := by
  simp [Fin.sum_univ_four,bary,coeff,real_inner_smul_left,inner_add_left]
  ring

variable {v} (hd : orientedVolume v ≠ 0)
include hd

lemma key (i j : I) : bary v (v j) i = if i = j then 1 else 0 := by
  let a := v 1-v 0
  let b := v 2-v 0
  let c := v 3-v 0
  have h₁ : ⟪perp b c,a⟫ = orientedVolume v := perp_dot b c a
  have h₂ : ⟪perp c a,b⟫ = orientedVolume v :=
    (perp_dot c a b).trans (cyclic a b c).symm
  have h₃ : ⟪perp a b,c⟫ = orientedVolume v :=
    (perp_dot a b c).trans (cyclic c a b)
  have h₄ := same a b
  have h₅ := same b c
  have h₆ := same c a
  dsimp [a,b,c] at h₁ h₂ h₃ h₄ h₅ h₆
  fin_cases i <;> fin_cases j <;>
    simp [bary,coeff,real_inner_smul_left,inner_add_left,h₁,h₂,h₃,
      h₄.1,h₄.2,h₅.1,h₅.2,h₆.1,h₆.2,hd]

lemma reconstruction (x : V) : (∑ i, bary v x i • v i) = x := by
  have e := congrArg (fun t : V => (orientedVolume v)⁻¹ • t)
    (recover (v 1-v 0) (v 2-v 0) (v 3-v 0) (x-v 0))
  change _ = (orientedVolume v)⁻¹ • (orientedVolume v • (x-v 0)) at e
  rw [inv_smul_smul₀ hd] at e
  simp only [Fin.sum_univ_four]
  calc
    _ = v 0 + (orientedVolume v)⁻¹ •
      (⟪perp (v 2-v 0) (v 3-v 0),x-v 0⟫ • (v 1-v 0) +
       ⟪perp (v 3-v 0) (v 1-v 0),x-v 0⟫ • (v 2-v 0) +
       ⟪perp (v 1-v 0) (v 2-v 0),x-v 0⟫ • (v 3-v 0)) := by
         simp [bary,coeff,real_inner_smul_left,inner_add_left]
         module
    _ = x := by rw [e]; abel

lemma norm_pos (i : I) : 0 < ‖coeff v i‖ := by
  obtain ⟨ne,_⟩ := indices i
  apply norm_pos_iff.mpr
  intro he
  have hi := key hd i i
  have hj := key hd i (j1 i)
  simp [bary,he,ne.symm] at hi hj
  grind

end Raw
end
end Steiner

open scoped RealInnerProductSpace
namespace Steiner.Raw
noncomputable section

variable (v : I → V)

def radius := 1 / ∑ i, ‖coeff v i‖
def center := ∑ i, (radius v * ‖coeff v i‖) • v i
def vert (i : I) := (radius v)⁻¹ • (v i - center v)
def outward (i : I) := -(‖coeff v i‖⁻¹) • coeff v i

variable {v} (hd : orientedVolume v ≠ 0)
include hd

lemma radius_pos : 0 < radius v :=
  div_pos zero_lt_one (Finset.sum_pos (fun i _ => norm_pos hd i) Finset.univ_nonempty)

lemma center_weights : (∑ i, radius v * ‖coeff v i‖) = 1 := by
  rw [← Finset.mul_sum]
  exact div_mul_cancel₀ _ (Finset.sum_pos (fun i _ => norm_pos hd i) Finset.univ_nonempty).ne'

lemma bary_linear {w : I → ℝ} (hw : ∑ i, w i = 1) (j : I) :
    bary v (∑ i, w i • v i) j = w j := by
  calc
    _ = ∑ i, w i * bary v (v i) j := by
      simp only [bary,inner_sub_right,inner_sum,real_inner_smul_right,
        mul_add,mul_sub,Finset.sum_add_distrib,Finset.sum_sub_distrib,
        ← Finset.sum_mul,hw,one_mul]
    _ = w j := by simp [key hd]

lemma bary_center (i : I) : bary v (center v) i = radius v * ‖coeff v i‖ :=
  bary_linear hd (center_weights hd) i

lemma outward_length (i : I) : ‖outward v i‖ = 1 := by
  rw [outward,norm_smul,norm_neg,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr (norm_pos hd i)),
    inv_mul_cancel₀ (norm_pos hd i).ne']

lemma offset (i : I) (x : V) :
    ⟪outward v i, (radius v)⁻¹ • (x - center v)⟫ =
      1 - bary v x i / (radius v * ‖coeff v i‖) := by
  have n := (norm_pos hd i).ne'
  have r := (radius_pos hd).ne'
  have h : ⟪coeff v i, x - center v⟫ = bary v x i - radius v * ‖coeff v i‖ := by
    rw [← bary_center hd]
    simp only [bary,inner_sub_right]
    ring
  rw [outward,real_inner_smul_left,real_inner_smul_right,h]
  field_simp
  ring

lemma spans (x : V) :
    ∃ w : I → ℝ, (∑ i, w i) = 1 ∧ (∑ i, w i • vert v i) = x := by
  let y := center v + radius v • x
  refine ⟨bary v y,sum_bary v y,?_⟩
  simp only [vert,smul_comm (bary v y _) (radius v)⁻¹,← Finset.smul_sum,
    smul_sub,Finset.sum_sub_distrib,reconstruction hd,← Finset.sum_smul,sum_bary,one_smul]
  rw [show y = center v + radius v • x from rfl,← smul_sub,add_sub_cancel_left,inv_smul_smul₀ (radius_pos hd).ne']

/-- The normalized frame of any four input vertices with nonzero volume. -/
def normalized (v : I → V) (hd : orientedVolume v ≠ 0) : Frame where
  v := vert v
  n := outward v
  unit := outward_length hd
  incident := by
    intro i j h
    rw [vert,offset hd,key hd,ite_eq_right h,zero_div,sub_zero]
  inside := by
    intro i
    rw [vert,offset hd,key hd,ite_eq_left rfl]
    exact sub_lt_self _ (div_pos zero_lt_one (mul_pos (radius_pos hd) (norm_pos hd i)))
  spans := spans hd

end
end Steiner.Raw

open scoped RealInnerProductSpace
namespace Steiner.Raw
noncomputable section

variable (v : I → V)

/-- The solid tetrahedron, as the convex hull of the input vertices. -/
def solid (x : V) := ∃ w : I → ℝ, (∑ i, w i) = 1 ∧ (∑ i, w i • v i) = x ∧ ∀ i, 0 ≤ w i

/-- The closed triangular face opposite vertex i. -/
def face (i : I) (x : V) :=
  ∃ w : I → ℝ, (∑ j, w j) = 1 ∧ (∑ j, w j • v j) = x ∧ (∀ j, 0 ≤ w j) ∧ w i = 0

def inside (b : Ball) : Prop :=
  0 < b.radius ∧ ∀ x : V, ‖x - b.center‖ ≤ b.radius → solid v x

def touches (b : Ball) (i : I) := ∃ x, ‖x - b.center‖ ≤ b.radius ∧ face v i x

def strict (b : Ball) :=
  inside v b ∧ ∃ i, (∀ j, j ≠ i → touches v b j) ∧ ¬ touches v b i

def inclusive (b : Ball) := inside v b ∧ ∃ i, ∀ j, j ≠ i → touches v b j

abbrev Strict := {S : Finset Ball // Trio (strict v) S}
abbrev Inclusive := {S : Finset Ball // Trio (inclusive v) S}

def rescale (b : Ball) : Ball :=
  ⟨center v + radius v • b.center, radius v * b.radius⟩

variable {v} (hd : orientedVolume v ≠ 0)
include hd

lemma solid_iff {x : V} : solid v x ↔ ∀ i, 0 ≤ bary v x i := by
  constructor
  · rintro ⟨w,hw,rfl,h⟩ i
    rw [bary_linear hd hw]
    exact h i
  exact fun h => ⟨bary v x,sum_bary v x,reconstruction hd x,h⟩

lemma face_iff {x : V} {i : I} : face v i x ↔ solid v x ∧ bary v x i = 0 := by
  constructor
  · rintro ⟨w,hw,rfl,h,hi⟩
    exact ⟨⟨w,hw,rfl,h⟩,(bary_linear hd hw _).trans hi⟩
  exact fun h => ⟨bary v x,sum_bary v x,reconstruction hd x,(solid_iff hd).mp h.1,h.2⟩

lemma bound (b : Ball) {x : V} (hx : ‖x - b.center‖ ≤ b.radius) (i : I) :
    bary v b.center i - b.radius * ‖coeff v i‖ ≤ bary v x i := by
  have h := (real_inner_le_norm (coeff v i) (b.center - x)).trans
    (mul_le_mul_of_nonneg_left ((norm_sub_rev _ _).le.trans hx) (norm_pos hd i).le)
  rw [inner_sub_right] at h
  simp only [bary,inner_sub_right]
  linarith only [h]

def tip (v : I → V) (b : Ball) (i : I) := b.center + b.radius • outward v i

lemma tip_spec {b : Ball} (hb : 0 < b.radius) (i : I) :
    ‖tip v b i - b.center‖ ≤ b.radius ∧
    bary v (tip v b i) i = bary v b.center i - b.radius * ‖coeff v i‖ := by
  constructor
  · rw [tip,add_sub_cancel_left,norm_smul,outward_length hd,Real.norm_eq_abs,abs_of_pos hb,mul_one]
  have h : ⟪coeff v i, outward v i⟫ = -‖coeff v i‖ := by
    rw [outward,real_inner_smul_right,real_inner_self_eq_norm_sq]
    have n := (norm_pos hd i).ne'
    field_simp
  simp only [tip,bary,inner_sub_right,inner_add_right,real_inner_smul_right,h]
  ring

lemma inside_iff (b : Ball) : inside v b ↔
    0 < b.radius ∧ ∀ i, b.radius * ‖coeff v i‖ ≤ bary v b.center i := by
  constructor
  · rintro ⟨hb,h⟩
    refine ⟨hb,fun i => ?_⟩
    obtain ⟨hx,he⟩ := tip_spec hd hb i
    have hp := (solid_iff hd).mp (h _ hx) i
    rw [he] at hp
    exact sub_nonneg.mp hp
  rintro ⟨hb,h⟩
  exact ⟨hb,fun x hx => (solid_iff hd).mpr fun i =>
    (sub_nonneg.mpr (h i)).trans (bound hd b hx i)⟩

lemma touches_iff {b : Ball} (hb : inside v b) (i : I) :
    touches v b i ↔ b.radius * ‖coeff v i‖ = bary v b.center i := by
  constructor
  · rintro ⟨x,hx,hi⟩
    have hp := bound hd b hx i
    rw [((face_iff hd).mp hi).2] at hp
    exact (((inside_iff hd b).mp hb).2 i).antisymm (sub_nonpos.mp hp)
  intro h
  obtain ⟨hx,he⟩ := tip_spec hd hb.1 i
  rw [h,sub_self] at he
  exact ⟨_,hx,(face_iff hd).mpr ⟨hb.2 _ hx, he⟩⟩

lemma support (x : V) (i : I) :
    bary v (center v + radius v • x) i =
      radius v * ‖coeff v i‖ * (1 - ⟪(normalized v hd).n i,x⟫) := by
  have he := offset hd i (center v + radius v • x)
  rw [add_sub_cancel_left,inv_smul_smul₀ (radius_pos hd).ne'] at he
  change _ = _ * (1 - ⟪outward v i,x⟫)
  rw [he,sub_sub_cancel,mul_div_cancel₀ _ (mul_pos (radius_pos hd) (norm_pos hd i)).ne']

lemma inside_rescale (b : Ball) :
    inside v (rescale v b) ↔ (normalized v hd).insideBall b := by
  rw [inside_iff hd]
  change 0 < radius v * b.radius ∧ (∀ i, radius v * b.radius * ‖coeff v i‖ ≤
    bary v (center v + radius v • b.center) i) ↔ _
  rw [mul_pos_iff_of_pos_left (radius_pos hd)]
  apply and_congr_right
  intro _
  apply forall_congr'
  intro i
  rw [support hd,mul_right_comm,mul_le_mul_iff_right₀ (mul_pos (radius_pos hd) (norm_pos hd i))]
  constructor <;> intro h <;> linarith

lemma touches_rescale {b : Ball} (hb : (normalized v hd).insideBall b) (i : I) :
    touches v (rescale v b) i ↔ (normalized v hd).contact i b := by
  rw [touches_iff hd ((inside_rescale hd _).mpr hb)]
  change radius v * b.radius * ‖coeff v i‖ = bary v (center v + radius v • b.center) i ↔ _
  rw [support hd,mul_right_comm,mul_right_inj' (mul_pos (radius_pos hd) (norm_pos hd i)).ne']
  unfold Frame.contact
  constructor <;> intro h <;> linarith

lemma strict_rescale (b : Ball) :
    strict v (rescale v b) ↔ (normalized v hd).strictBall b := by
  unfold strict
  rw [inside_rescale hd]
  constructor
  · rintro ⟨hb,i,hi,hn⟩
    exact ⟨i,⟨hb,fun j hj => (touches_rescale hd hb j).mp (hi j hj)⟩,
      fun h => hn ((touches_rescale hd hb i).mpr h)⟩
  rintro ⟨i,⟨hb,hi⟩,hn⟩
  exact ⟨hb,i,fun j hj => (touches_rescale hd hb j).mpr (hi j hj),
    fun h => hn ((touches_rescale hd hb i).mp h)⟩

lemma inclusive_rescale (b : Ball) :
    inclusive v (rescale v b) ↔ (normalized v hd).inclusiveBall b := by
  unfold inclusive
  rw [inside_rescale hd]
  constructor
  · rintro ⟨hb,i,hi⟩
    exact ⟨i,hb,fun j hj => (touches_rescale hd hb j).mp (hi j hj)⟩
  rintro ⟨i,hb,hi⟩
  exact ⟨hb,i,fun j hj => (touches_rescale hd hb j).mpr (hi j hj)⟩

end
end Steiner.Raw

open scoped RealInnerProductSpace
namespace Steiner.Raw
noncomputable section

variable {v : I → V} (hd : orientedVolume v ≠ 0)
include hd

def toPhysical (v : I → V) (hd : orientedVolume v ≠ 0) : Ball ≃ Ball where
  toFun := rescale v
  invFun b := ⟨(radius v)⁻¹ • (b.center - center v), b.radius / radius v⟩
  left_inv b := by
    ext1
    · exact (by simp [rescale,inv_smul_smul₀ (radius_pos hd).ne'])
    simp [rescale,mul_div_cancel_left₀ _ (radius_pos hd).ne']
  right_inv b := by
    ext1
    · simp [rescale,smul_inv_smul₀ (radius_pos hd).ne']
    simp [rescale,mul_div_cancel₀ _ (radius_pos hd).ne']

lemma distances (b c : Ball) :
    ‖(rescale v b).center - (rescale v c).center‖ = radius v * ‖b.center - c.center‖ := by
  simp only [rescale,add_sub_add_left_eq_sub,← smul_sub,norm_smul,Real.norm_eq_abs,
    abs_of_pos (radius_pos hd)]

lemma contacts_rescale (b c : Ball) :
    (rescale v b).contacts (rescale v c) ↔ b.contacts c := by
  unfold Ball.contacts
  rw [distances hd]
  change _ = radius v * b.radius + radius v * c.radius ↔ _
  rw [← mul_add,mul_right_inj' (radius_pos hd).ne']

lemma trip (P Q : Ball → Prop) (hp : ∀ b, Q (rescale v b) ↔ P b) (S : Finset Ball) :
    Trio P S ↔ Trio Q ((toPhysical v hd).finsetCongr S) := by
  have inj : Function.Injective (rescale v) := (toPhysical v hd).injective
  simp only [Trio,Equiv.finsetCongr_apply,Finset.card_map,Finset.forall_mem_map,
    show ∀ b, (toPhysical v hd).toEmbedding b = rescale v b from fun _ => rfl,
    hp,ne_eq,inj.eq_iff,contacts_rescale hd]

def strictEquiv (v : I → V) (hd : orientedVolume v ≠ 0) : (normalized v hd).Strict ≃ Strict v :=
  (toPhysical v hd).finsetCongr.subtypeEquiv (trip hd _ _ (strict_rescale hd))

def inclusiveEquiv (v : I → V) (hd : orientedVolume v ≠ 0) :
    (normalized v hd).Inclusive ≃ Inclusive v :=
  (toPhysical v hd).finsetCongr.subtypeEquiv (trip hd _ _ (inclusive_rescale hd))

def testBall (v : I → V) (hd : orientedVolume v ≠ 0) (i : I) :=
  rescale v ((normalized v hd).testBall i)

def touchesCount (v : I → V) (hd : orientedVolume v ≠ 0) :=
  Nat.card {p : Pair // p.1 < p.2 ∧ (testBall v hd p.1).contacts (testBall v hd p.2)}

lemma count_eq : touchesCount v hd = (normalized v hd).h := by
  unfold touchesCount Frame.h Frame.Touch Frame.edge Up testBall
  simp only [contacts_rescale hd,Frame.testBall_contact]

/-- Unnormalized Euclidean version. Four arbitrary vertices with nonzero
scalar triple product; containment is pointwise on the closed ball and a
face contact requires a point on the actual finite triangle. -/
theorem count :
    Finite (Strict v) ∧ Finite (Inclusive v) ∧ touchesCount v hd ≤ 2 ∧
    Nat.card (Strict v) = 4 - 2*touchesCount v hd ∧
    Nat.card (Inclusive v) = 4 - touchesCount v hd ∧
    Nonempty (Inclusive v) ∧ (Nonempty (Strict v) ↔ touchesCount v hd < 2) := by
  have e := strictEquiv v hd
  have f := inclusiveEquiv v hd
  obtain ⟨hf,hg,h1,h2,h3,h4,h5⟩ := (normalized v hd).steiner_count
  rw [count_eq hd,← Nat.card_congr e,← Nat.card_congr f]
  exact ⟨Finite.of_equiv _ e,Finite.of_equiv _ f,h1,h2,h3,f.nonempty_congr.mp h4,
    e.nonempty_congr.symm.trans h5⟩

def separated (v : I → V) (hd : orientedVolume v ≠ 0) (i j : I) :=
  (testBall v hd i).radius + (testBall v hd j).radius <
    ‖(testBall v hd i).center - (testBall v hd j).center‖

lemma separated_iff (i j : I) : separated v hd i j ↔ (normalized v hd).apart i j := by
  unfold separated testBall
  rw [distances hd]
  simp only [rescale,← mul_add,mul_lt_mul_iff_right₀ (radius_pos hd),Frame.apart]

theorem matching {i j k : I} (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
    (h : ¬ separated v hd i j) : separated v hd i k := by
  rw [separated_iff hd] at h ⊢
  exact (normalized v hd).test_matching ij ik jk h

end
end Steiner.Raw

namespace Steiner.Raw
noncomputable section

variable {v : I → V} (hd : orientedVolume v ≠ 0)
include hd

def inball (v : I → V) : Ball := ⟨center v,radius v⟩

omit hd in
lemma inball_eq (v : I → V) : rescale v Frame.insphere = inball v := by
  simp [rescale,Frame.insphere,inball]

lemma unique_insphere (b : Ball) :
    inside v b ∧ (∀ i, touches v b i) ↔ b = inball v := by
  obtain ⟨a,rfl⟩ := (toPhysical v hd).surjective b
  let T := normalized v hd
  change inside v (rescale v a) ∧ (∀ i, touches v (rescale v a) i) ↔ rescale v a = inball v
  have inj : Function.Injective (rescale v) := (toPhysical v hd).injective
  rw [inside_rescale hd,← inball_eq,inj.eq_iff]
  constructor
  · rintro ⟨hb,h⟩
    have hi : T.inclusiveBall a := ⟨0,hb,fun j _ => (touches_rescale hd hb j).mp (h j)⟩
    rcases (T.inc_iff a).mp hi with ⟨j,_,hj⟩ | e
    · exact (hj ((touches_rescale hd hb j).mp (h j))).elim
    exact e
  intro he
  subst a
  have h : T.insideBall Frame.insphere := by simp [Frame.insideBall,Frame.insphere]
  exact ⟨h,fun i => (touches_rescale hd h i).mpr (by simp [Frame.contact,Frame.insphere])⟩

theorem unique_test (b : Ball) (i : I) :
    inside v b ∧ (∀ j, j ≠ i → touches v b j) ∧ (inball v).contacts b ↔ b = testBall v hd i := by
  obtain ⟨a,rfl⟩ := (toPhysical v hd).surjective b
  let T := normalized v hd
  change inside v (rescale v a) ∧ (∀ j, j ≠ i → touches v (rescale v a) j) ∧
    (inball v).contacts (rescale v a) ↔ rescale v a = rescale v (T.testBall i)
  have inj : Function.Injective (rescale v) := (toPhysical v hd).injective
  rw [inside_rescale hd,← inball_eq,contacts_rescale hd,inj.eq_iff]
  constructor
  · rintro ⟨hb,h,hc⟩
    have ha : T.atCorner i a := ⟨hb,fun j hj => (touches_rescale hd hb j).mp (h j hj)⟩
    obtain ⟨x,hx,hx',rfl⟩ := (T.corner_iff i a).mp ha
    rcases hx.eq_or_lt with e|e
    · rw [← e] at hc
      norm_num [Frame.corner,Frame.insphere,Ball.contacts] at hc
    rw [(T.insphere_test ⟨e,hx'⟩).mp hc]
    rfl
  intro he
  subst a
  have ha := ((T.strict_iff i _).mpr ⟨_,test_open (T.A_gt i),rfl⟩).1
  exact ⟨ha.1,fun j hj => (touches_rescale hd ha.1 j).mpr (ha.2 j hj),T.test_contact i⟩

end
end Steiner.Raw


open scoped RealInnerProductSpace
noncomputable section
namespace Steiner

namespace Build
variable {v w : I → V}

lemma splice {x : ℝ} (h : Build w x) (hw : ∀ i j, Build v (w i j)) : Build v x := by
  induction h with
  | coord i j => exact hw i j
  | zero => exact zero
  | one => exact one
  | add _ _ a b => exact a.add b
  | sub _ _ a b => exact a.sub b
  | mul _ _ a b => exact a.mul b
  | div _ _ e a b => exact a.div b e
  | sqrt _ e a => exact a.sqrt e

def vecB (x : V) := ∀ j, Build v (x j)

variable {a b : V}

lemma vecB.sub (ha : vecB (v:=v) a) (hb : vecB (v:=v) b) : vecB (v:=v) (a-b) :=
  fun j => (ha j).sub (hb j)

lemma vecB.add (ha : vecB (v:=v) a) (hb : vecB (v:=v) b) : vecB (v:=v) (a+b) :=
  fun j => (ha j).add (hb j)

lemma vecB.smul {r : ℝ} (hr : Build v r) (ha : vecB (v:=v) a) : vecB (v:=v) (r • a) :=
  fun j => hr.mul (ha j)

lemma inv {r : ℝ} (hr : Build v r) (ne : r ≠ 0) : Build v (r⁻¹) := by
  rw [← one_div]; exact one.div hr ne

lemma vecB.perp (ha : vecB (v:=v) a) (hb : vecB (v:=v) b) :
    vecB (v:=v) (Raw.perp a b) := by
  intro j
  fin_cases j
  · exact ((ha 1).mul (hb 2)).sub ((ha 2).mul (hb 1))
  · exact ((ha 2).mul (hb 0)).sub ((ha 0).mul (hb 2))
  exact ((ha 0).mul (hb 1)).sub ((ha 1).mul (hb 0))

lemma vecB.base (i : I) : vecB (v:=v) (v i) := coord i
end Build

namespace Raw
open Build Build.vecB
variable {v : I → V} (hd : orientedVolume v ≠ 0)
include hd

lemma coeff_construct (i : I) : vecB (v:=v) (coeff v i) := by
  have a := (base (v:=v) 1).sub (base 0)
  have b := (base (v:=v) 2).sub (base 0)
  have c := (base (v:=v) 3).sub (base 0)
  have h : Build v (orientedVolume v) := by
    rw [orientedVolume,← perp_dot]
    exact Build.inner (b.perp c) a
  apply Build.vecB.smul (h.inv hd)
  fin_cases i
  · have e := ((b.perp c).add (c.perp a)).add (a.perp b)
    exact fun j => (e j).neg
  · exact b.perp c
  · exact c.perp a
  exact a.perp b

lemma norm_construct (i : I) : Build v ‖coeff v i‖ := Build.length (coeff_construct hd i)

lemma radius_construct : Build v (radius v) := by
  refine Build.one.div ?_ (Finset.sum_pos (fun i _ => norm_pos hd i) Finset.univ_nonempty).ne'
  rw [Fin.sum_univ_four]
  exact (((norm_construct hd 0).add (norm_construct hd 1)).add
    (norm_construct hd 2)).add (norm_construct hd 3)

lemma center_construct : vecB (v:=v) (center v) := by
  have h (i : I) := Build.vecB.smul ((radius_construct hd).mul (norm_construct hd i)) (base i)
  rw [center,Fin.sum_univ_four]
  exact (((h 0).add (h 1)).add (h 2)).add (h 3)

lemma constructible (i : I) : vecB (v:=v) ((normalized v hd).v i) :=
  Build.vecB.smul ((radius_construct hd).inv (radius_pos hd).ne')
    ((base i).sub (center_construct hd))

/-- Every coordinate is built from the original unnormalized input. -/
theorem construct {i j : I} (ij : i ≠ j) (h : ¬ separated v hd i j) :
    ∃ S : Inclusive v, ∀ b ∈ S.val, Build v b.radius ∧ ∀ k, Build v (b.center k) := by
  have he : ¬ (normalized v hd).disjointTests :=
    fun ht => h ((separated_iff hd i j).mpr (ht ij))
  obtain ⟨S,hS⟩ := (normalized v hd).squareRoots he
  refine ⟨inclusiveEquiv v hd S,?_⟩
  intro b hb
  change b ∈ S.val.map (toPhysical v hd).toEmbedding at hb
  obtain ⟨a,ha,rfl⟩ := Finset.mem_map.mp hb
  obtain ⟨hr,hc⟩ := hS a ha
  have hx : vecB (v:=v) a.center := fun k => (hc k).splice (constructible hd)
  exact ⟨(radius_construct hd).mul (hr.splice (constructible hd)),
    (center_construct hd).add (Build.vecB.smul (radius_construct hd) hx)⟩

end Raw
end Steiner
