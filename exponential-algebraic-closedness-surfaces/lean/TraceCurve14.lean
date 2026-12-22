module
public import ExactCurve14
@[expose] public section
noncomputable section
open Set Filter Topology
namespace EAC.ResultI.Count.HP.Uniform.Trace14
open Geo
variable {b : Bool} {I α : Type} {n r B K L : ℕ} {U : Set (α → ℂ)}
variable {X Y : Set (Space n)}

def Inside (D : Sheet r B n) (X : Set (Space n)) :=
  ∀ t ∈ Ioo (0:ℝ) 1, (fun j => D.val j 0 t) ∈ X

/-- A common finite-dimensional family of exact formulas for the zeroth sheet,
not just an unrestricted pointwise assertion of semialgebraicity. -/
def Recipe {I : Type} {n : ℕ} (F : (I → ℝ) → ℝ → Space n) (v : ℝ → Space n) :=
  (∃ c, ∀ s, v s = c) ∨ ∃ x a d, ∀ s, v s = F x (a+d*s)

def Trace (Q : (ℝ → Space n) → Prop) (D : Sheet r B n) :=
  Q (fun t j => D.val j 0 t)

variable {Q : (ℝ → Space n) → Prop}

/-- Every witness comes from a single whole chart which stays inside X.
Unused padding charts need not map into the empty set. -/
def Pack (Q : (ℝ → Space n) → Prop) (r B K : ℕ) (X : Set (Space n)) :=
  ∃ D : Fin K → Sheet r B n, ∀ x ∈ X, ∃ i t, t ∈ Ioo (0:ℝ) 1 ∧
    (∀ j, (D i).val j 0 t = x j) ∧ Inside (D i) X ∧ Trace Q (D i)

theorem pad [Fintype I] (h : Fintype.card I ≤ K) (D : I → Sheet r B n)
    (hc : ∀ x ∈ X, ∃ i t, t ∈ Ioo (0:ℝ) 1 ∧ (∀ j, (D i).val j 0 t = x j) ∧ Inside (D i) X ∧ Trace Q (D i)) :
    Pack Q r B K X := by
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (α := I) (β := Fin K) (by simpa using h)
  let z : Sheet r B n := constant _ _ 0 (by intro i; simp)
  refine ⟨Function.extend e D (fun _ => z),fun x hx => ?_⟩
  obtain ⟨i,t,ht,he,hi,tr⟩ := hc x hx
  exact ⟨e i,t,ht,by rwa [e.injective.extend_apply],by rwa [e.injective.extend_apply],by rwa [e.injective.extend_apply]⟩

theorem merge [Fintype I] (S : I → Set (Space n)) (m : I → ℕ)
    (bound : ∑ i, m i ≤ K) (h : ∀ i, Pack Q r B (m i) (S i))
    (hsub : ∀ i, S i ⊆ X) (hc : ∀ x ∈ X, ∃ i, x ∈ S i) : Pack Q r B K X := by
  choose D hD using h
  apply pad (I := Σ i, Fin (m i)) (by simpa [Fintype.card_sigma] using bound)
    (fun a => D a.1 a.2)
  intro x hx
  obtain ⟨i,hi⟩ := hc x hx
  obtain ⟨k,t,ht,he,hin,tr⟩ := hD i _ hi
  exact ⟨⟨i,k⟩,t,ht,he,fun v hv => hsub i (hin v hv),tr⟩

theorem vacant : Pack Q r B K (∅ : Set (Space n)) :=
  ⟨fun _ => constant _ _ 0 (by intro i; simp),by simp⟩

theorem one (hQ : ∀ c : Space n, Q (fun _ => c)) (x : Space n) (hx : inBox x) : Pack Q r B 1 {x} := by
  refine ⟨fun _ => constant _ _ _ hx,?_⟩
  rintro y (rfl : y = x)
  exact ⟨0,1/2,by norm_num,fun _ => rfl,fun _ _ => rfl,hQ y⟩
theorem assemble {G : (ℝ → Space n) → Prop} (hG : ∀ c : Space n, G (fun _ => c))
    {P : ℝ → Prop} {f : ℝ → Space n} {Q : ℝ → Prop}
    (box : ∀ t, P t → inBox (f t)) {s : Finset ℝ} (hs : s.card ≤ K)
    (h : ∀ t ∉ s, Q t ∧ (t ∈ interior {z | P z} ∨ t ∈ interior {z | ¬P z}))
    (patch : ∀ a d : ℝ, 0 ≤ a → a < d → d ≤ 1 →
      (∀ t ∈ Ioo a d, Q t) → (∀ t ∈ Ioo a d, P t) →
      Pack G r B L (f '' Ioo a d)) :
    Pack G r B (cost K L) (Span f P) := by
  classical
  let z := insert (0:ℝ) (insert 1 s)
  have hz : z.card ≤ K + 2 := by
    unfold z
    exact (Finset.card_insert_le ..).trans (Nat.succ_le_succ ((Finset.card_insert_le ..).trans (Nat.succ_le_succ hs)))
  let Good := fun a d : ℝ => 0 ≤ a ∧ a < d ∧ d ≤ 1 ∧
    (∀ t ∈ Ioo a d, Q t) ∧ (∀ t ∈ Ioo a d, P t)
  let S : (↥z ⊕ (↥z × ↥z)) → Set (Space n) :=
    Sum.elim (fun a => if a.val ∈ Icc (0:ℝ) 1 ∧ P a.val then {f a.val} else ∅)
      (fun p => if Good p.1.val p.2.val then f '' Ioo p.1.val p.2.val else ∅)
  refine merge S (Sum.elim (fun _ => 1) (fun _ => L)) ?_ ?_ ?_ ?_
  · simp only [Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,Finset.sum_const,
      Finset.card_univ,Fintype.card_prod,Fintype.card_coe,smul_eq_mul,mul_one]
    exact Nat.add_le_add hz (Nat.mul_le_mul_right L (Nat.mul_le_mul hz hz))
  · rintro (a|⟨a,d⟩)
    · simp only [S,Sum.elim_inl]
      split
      · exact one hG _ (box _ (show _ ∧ _ from ‹_›).2)
      exact vacant
    simp only [S,Sum.elim_inr]
    split
    · rename_i e
      exact patch _ _ e.1 e.2.1 e.2.2.1 e.2.2.2.1 e.2.2.2.2
    exact vacant
  · rintro (a|⟨a,d⟩)
    · simp only [S,Sum.elim_inl]
      split
      · rename_i H
        rintro _ rfl
        exact ⟨a.val,H.1,H.2,rfl⟩
      exact empty_subset _
    simp only [S,Sum.elim_inr]
    split
    · rename_i H
      rintro _ ⟨v,hv,rfl⟩
      exact ⟨v,⟨H.1.trans hv.1.le,hv.2.le.trans H.2.2.1⟩,H.2.2.2.2 v hv,rfl⟩
    exact empty_subset _
  rintro _ ⟨t,ht,hp,rfl⟩
  by_cases he : t ∈ z
  · exact ⟨.inl ⟨t,he⟩,by simp [S,ht.1,ht.2,hp]⟩
  have h0 : (0:ℝ) ∈ z := by simp [z]
  have h1 : (1:ℝ) ∈ z := by simp [z]
  have lt0 := ht.1.lt_of_ne (fun e => he (e ▸ h0))
  have lt1 := ht.2.lt_of_ne (fun e => he (e.symm ▸ h1))
  obtain ⟨a,⟨ha,hat⟩,hmax⟩ := ((z.finite_toSet.inter_of_left (Iio t)).isCompact).exists_isGreatest
    ⟨0,h0,lt0⟩
  obtain ⟨d,⟨hd,hdt⟩,hmin⟩ := ((z.finite_toSet.inter_of_left (Ioi t)).isCompact).exists_isLeast
    ⟨1,h1,lt1⟩
  have ht' : t ∈ Ioo a d := ⟨hat,hdt⟩
  have H (v) (hv : v ∈ Ioo a d) := h v (by
    intro hvs
    have hvz : v ∈ z := by simp [z,hvs]
    rcases lt_trichotomy v t with hl|rfl|hr
    · exact hv.1.not_ge (hmax ⟨hvz,hl⟩)
    · exact he hvz
    exact hv.2.not_ge (hmin ⟨hvz,hr⟩))
  have hgood : Good a d := ⟨hmax ⟨h0,lt0⟩,ht'.1.trans ht'.2,hmin ⟨h1,lt1⟩,fun v hv => (H v hv).1,
    (fixed (I := Empty) (P := fun _ => P) (x := 0) (fun v hv => (H v hv).2)).resolve_right
      fun hn => hn t ht' hp⟩
  refine ⟨.inr (⟨a,ha⟩,⟨d,hd⟩),?_⟩
  simpa only [S,Sum.elim_inr,ite_eq_left hgood] using (mem_image_of_mem f ht')

variable {B : ℕ} {f : (I → ℝ) → ℝ → Space n} {x : I → ℝ}

theorem halves {a d : ℝ} (ha : 0 ≤ a) (had : a < d) (hd : d ≤ 1)
    (h : ∀ t ∈ Ioo a d, Clean r f x t)
    (hb : ∀ t ∈ Ioo a d, inBox (f x t)) (hl : Lip B (f x) (fun z => z ∈ Ioo a d)) :
    Pack (Recipe f) r B 3 (f x '' Ioo a d) := by
  let v := (d-a)/2
  have hv : 0 < v := by unfold v; linarith
  have hv' : |v| ≤ 1 := by rw [abs_of_pos hv]; unfold v; linarith
  have hL : MapsTo (fun t => a + v*t) (Ioo (0:ℝ) 2) (Ioo a d) := by
    intro t ht
    change a + v*t ∈ Ioo a d
    have e := mul_lt_mul_of_pos_left ht.2 hv
    have e' := mul_pos hv ht.1
    constructor <;> unfold v at * <;> linarith
  have hR : MapsTo (fun t => d + -v*t) (Ioo (0:ℝ) 2) (Ioo a d) := by
    intro t ht
    change d + -v*t ∈ Ioo a d
    have e := mul_lt_mul_of_pos_left ht.2 hv
    have e' := mul_pos hv ht.1
    constructor <;> unfold v at * <;> linarith
  let L : Sheet r B n := ⟨_,affine_profile h hb hl hv' hL⟩
  let R : Sheet r B n := ⟨_,affine_profile h hb hl (by rwa [abs_neg]) hR⟩
  let M := constant r B (f x (a+v)) (hb _ (by constructor <;> unfold v <;> linarith))
  have hl : Inside L (f x '' Ioo a d) := by
    intro t ht
    exact ⟨a+v*t,hL ⟨ht.1,ht.2.trans (by norm_num)⟩,by funext j; simp [L,affine,jet]⟩
  have hr : Inside R (f x '' Ioo a d) := by
    intro t ht
    exact ⟨d+ -v*t,hR ⟨ht.1,ht.2.trans (by norm_num)⟩,by funext j; simp [R,affine,jet]⟩
  have hm : Inside M (f x '' Ioo a d) := fun _ _ =>
    ⟨a+v,by constructor <;> unfold v <;> linarith,rfl⟩
  refine ⟨![L,R,M],?_⟩
  rintro _ ⟨t,ht,rfl⟩
  rcases lt_trichotomy t (a+v) with ht'|rfl|ht'
  · have he : a + v*((t-a)/v) = t := by field_simp;ring
    refine ⟨0,(t-a)/v,⟨div_pos (sub_pos.mpr ht.1) hv,(div_lt_one hv).mpr (by linarith)⟩,(fun j => ?_),hl,Or.inr ⟨x,a,v,fun t => by funext j; simp [L,affine,jet]⟩⟩
    change affine (f x) a v j 0 _ = _
    simp only [affine,jet,he,pow_zero,mul_one]
  · exact ⟨2,1/2,by norm_num,fun _ => rfl,hm,Or.inl ⟨f x (a+v),fun _ => rfl⟩⟩
  have he : d + -v*((d-t)/v) = t := by field_simp;ring
  refine ⟨1,(d-t)/v,⟨div_pos (sub_pos.mpr ht.2) hv,(div_lt_one hv).mpr (by unfold v at *; linarith)⟩,
    (fun j => ?_),hr,Or.inr ⟨x,d,-v,fun t => by funext j; simp [R,affine,jet]⟩⟩
  change affine (f x) d (-v) j 0 _ = _
  simp only [affine,jet,he,pow_zero,mul_one]

theorem lipschitz [Fintype I] (u : Scalar b) (hf : Curve b f)
    {P : (I → ℝ) → ℝ → Prop} (hp : Test b P) (r B : ℕ) :
    ∃ K, ∀ x, (∀ t, P x t → inBox (f x t)) → Lip B (f x) (P x) →
      Pack (Recipe f) r B K (Span (f x) (P x)) := by
  obtain ⟨K,hK⟩ := (partition u hf r).both (cuts u (P := P) hp)
  refine ⟨cost K 3,fun x hb hl => ?_⟩
  obtain ⟨s,hs,he⟩ := hK x
  exact assemble (Q := Clean r f x) (fun c => Or.inl ⟨c,fun _ => rfl⟩) hb hs he fun a d ha had hd h hP =>
    halves ha had hd h (fun t ht => hb t (hP t ht))
      (fun t ht z hz => hl t (hP _ ht) z (hP _ hz))

theorem uniform_curves [Fintype I] (u : Scalar b) (hf : Curve b f)
    {P : (I → ℝ) → ℝ → Prop} (hp : Test b P) (r : ℕ) :
    ∃ K, ∀ x, (∀ t, P x t → inBox (f x t)) →
      Pack (Recipe (walk f)) r (speed n) K (Span (f x) (P x)) := by
  have hA : Test b (active f) := exists_test (R := back f) (back_form hf)
  obtain ⟨L,hL⟩ := lipschitz u (walk_form hf) (P := active f) hA r (speed n)
  obtain ⟨K,hK⟩ := (partition u hf 0).both (cuts u (P := P) hp)
  refine ⟨cost K L,fun x hb => ?_⟩
  obtain ⟨s,hs,he⟩ := hK x
  apply assemble (Q := Clean 0 f x) (fun c => Or.inl ⟨c,fun _ => rfl⟩) hb hs he
  intro a d ha _ hd h hP
  obtain ⟨v,hv⟩ := pick h
  have H := fun t ht => hb t (hP t ht)
  have ee : Span (walk f (send x v a d)) (active f (send x v a d)) = f x '' Ioo a d := by
    ext z
    constructor
    · rintro ⟨s,_,⟨t,ht,rfl⟩,rfl⟩
      exact ⟨t,ht,(at_clock hv ht).symm⟩
    rintro ⟨t,ht,rfl⟩
    exact ⟨_,clock_inside hv ha hd H ht,⟨t,ht,rfl⟩,at_clock hv ht⟩
  rw [← ee]
  exact hL (send x v a d) (walk_box hv H) (walk_lip hv) 

end EAC.ResultI.Count.HP.Uniform.Trace14
end
