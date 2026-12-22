module
public import ExactCell14
@[expose] public section
noncomputable section
open Set
namespace EAC.ResultI.Count.HP.Uniform.Exact14
open Geo
variable {b : Bool} {I : Type} [Fintype I] {P : (I → ℝ) → ℝ → Prop}

def rim (P : (I → ℝ) → ℝ → Prop) (x : I → ℝ) (t : ℝ) :=
  t=(-1) ∨ t=1 ∨ ¬Split P x t

omit [Fintype I] in
theorem rim_test (hp : Test b P) : Test b (rim P) := by
  intro α U x t hx ht
  have hn : Test b (fun x t => ¬P x t) := fun hx ht => (hp hx ht).neg
  exact either (eq ht (c (-1))) (either (eq ht (c 1))
    ((either (inside (P := P) hp hx ht) (inside (P := fun x t => ¬P x t) hn hx ht)).neg))

theorem rim_bound (u : Scalar b) (hp : Test b P) :
    ∃ K, ∀ x, Size (rim P x) K := by
  classical
  obtain ⟨K,hK⟩ := cuts u hp
  refine ⟨K+2,fun x s hs => ?_⟩
  obtain ⟨T,hT,he⟩ := hK x
  have sub : s ⊆ insert (-1:ℝ) (insert 1 T) := by
    intro t ht
    rcases hs t ht with h|h|h
    · simp [h]
    · simp [h]
    have H : t ∈ T := by_contra fun H => h (he t H)
    simp [H]
  exact (Finset.card_le_card sub).trans
    ((Finset.card_insert_le ..).trans (Nat.succ_le_succ ((Finset.card_insert_le ..).trans (Nat.succ_le_succ hT))))

omit [Fintype I] in
theorem rim_or_interval {x : I → ℝ} (hK : Size (rim P x) K) {t : ℝ}
    (ht : t ∈ Icc (-1:ℝ) 1) (hpt : P x t) :
    (rim P x t) ∨ ∃ a d, rim P x a ∧ rim P x d ∧ a ∈ Icc (-1:ℝ) 1 ∧
      d ∈ Icc (-1:ℝ) 1 ∧ t ∈ Ioo a d ∧ ∀ v ∈ Ioo a d, P x v := by
  classical
  by_cases he : rim P x t
  · exact .inl he
  right
  have fin : {v | rim P x v}.Finite := by
    by_contra h
    obtain ⟨s,hs,e⟩ := Set.Infinite.exists_subset_card_eq h (K+1)
    have h' := hK s (fun _ h => hs h)
    omega
  have hl : -1 < t := ht.1.lt_of_ne fun e => he (.inl e.symm)
  have hr : t < 1 := ht.2.lt_of_ne fun e => he (.inr (.inl e))
  obtain ⟨a,⟨ha,hat⟩,hmax⟩ := (fin.inter_of_left (Iio t)).isCompact.exists_isGreatest
    ⟨-1,Or.inl rfl,hl⟩
  obtain ⟨d,⟨hd,htd⟩,hmin⟩ := (fin.inter_of_left (Ioi t)).isCompact.exists_isLeast
    ⟨1,Or.inr (.inl rfl),hr⟩
  have ha' : -1 ≤ a := hmax ⟨Or.inl rfl,hl⟩
  have hd' : d ≤ 1 := hmin ⟨Or.inr (.inl rfl),hr⟩
  refine ⟨a,d,ha,hd,⟨ha',hat.le.trans ht.2⟩,⟨ht.1.trans htd.le,hd'⟩,⟨hat,htd⟩,?_⟩
  have split (s) (hs : s ∈ Ioo a d) : Split P x s := by
    by_contra h
    have H : rim P x s := .inr (.inr h)
    rcases lt_trichotomy s t with e|rfl|e
    · exact hs.1.not_ge (hmax ⟨H,e⟩)
    · exact he H
    exact hs.2.not_ge (hmin ⟨H,e⟩)
  exact (fixed (P := P) split).resolve_right (fun h => h t ⟨hat,htd⟩ hpt)

def vertical (F : (I → ℝ) → Set (Space 2)) (d : Option I → ℝ) (t : ℝ) :=
  ![d none,t] ∈ F (d ∘ some)

omit [Fintype I] in
theorem vertical_form {F : (I → ℝ) → Set (Space 2)} (hf : Format b F) : Test b (vertical F) := by
  intro α U d t hd ht
  apply SurfaceCount.evalFormat hf (x := fun a => d a ∘ some) (fun i => hd (some i))
  intro j
  fin_cases j
  · exact hd none
  exact ht

def field (d : I → ℝ) (s : ℝ) : Option I → ℝ := fun i => i.elim s d

def axis (t : ℝ) := 2*t-1
theorem axis_term {α : Type} {U : Set (α → ℂ)} {t : α → ℝ} (ht : T b U t) :
    T b U (fun a => axis (t a)) := sub (Ruled.mul_term (c 2) ht) (c 1)

def three (p q : (Option I → ℝ) → ℝ → ℝ) (d : I → ℝ) (t : ℝ) : Space 3 :=
  ![axis t,p (field d (axis t)) 0,q (field d (axis t)) 0]

omit [Fintype I] in
theorem three_curve {p q : (Option I → ℝ) → ℝ → ℝ} (hp : MapR b p) (hq : MapR b q) :
    Curve b (three p q) := by
  intro j α U d t y hd ht hy
  have hw : V b U (fun a => field (d a) (axis (t a))) := by
    intro k
    cases k with
    | none => exact axis_term ht
    | some i => exact hd i
  fin_cases j
  · exact eq (axis_term ht) hy
  · exact hp hw (c 0) hy
  exact hq hw (c 0) hy

def admissible (F : (I → ℝ) → Set (Space 2)) (d : I → ℝ) (z : Space 3) :=
  inBox z ∧ ∀ v ∈ Ioo (0:ℝ) 1, liftCell z v ∈ F d

omit [Fintype I] in
theorem admissible_form {F : (I → ℝ) → Set (Space 2)} (hf : Format b F)
    {α : Type} {U : Set (α → ℂ)} {d : α → I → ℝ} {z : α → Space 3}
    (hd : V b U d) (hz : V b U z) : Form b U (fun a => admissible F (d a) (z a)) := by
  refine (box_form hz).conj ?_
  apply allR
  refine imp ((lt (c 0) (fresh b U)).conj (lt (fresh b U) (c 1))) ?_
  apply SurfaceCount.evalFormat hf (wv hd)
  intro j
  fin_cases j
  · exact w (hz 0)
  exact Ruled.add_term (Ruled.mul_term (sub (c 1) (fresh b U)) (w (hz 1)))
    (Ruled.mul_term (fresh b U) (w (hz 2)))

omit [Fintype I] in
theorem adm_test {F : (I → ℝ) → Set (Space 2)} (hf : Format b F)
    {f : (I → ℝ) → ℝ → Space 3} (h : Curve b f) :
    Test b (fun x t => admissible F x (f x t)) := by
  intro α U x t hx ht
  exact Ruled.plug_curve h hx ht (fun a z => admissible F (x a) z)
    (admissible_form hf (fun j => old (hx j) 3) (freshV b U 3))


theorem GuardedCover.increase {n p r K A B : ℕ} {X : Set (Space n)}
    (h : GuardedCover p r K A X) (le : A ≤ B) : GuardedCover p r K B X := by
  obtain ⟨g,hg,he⟩ := h
  exact ⟨g,fun i j => (hg i j).mono le,he⟩

/-- Uniform exact-image C^r square charts of each planar semialgebraic
base set. The witnessing square cannot exit its cell. Boundary curves,
isolated points and empty slices are included without closing open cells. -/
theorem planar {F : (I → ℝ) → Set (Space 2)} (u : Scalar b) (hf : Format b F)
    {r : ℕ} (hr : 0 < r) :
    ∃ K B : ℕ, ∀ x, (∀ z ∈ F x, inBox z) → GuardedCover 2 r K B (F x) := by
  classical
  let P := vertical F
  have hp : Test b P := vertical_form hf
  obtain ⟨N,hN⟩ := rim_bound u hp
  obtain ⟨p,H,number⟩ := ranks N (R := fun d _ t => rim P d t)
    (fun hd _ ht => rim_test hp hd ht)
  let J := Fin N × Fin N
  let Z := fun (i : J) => three (p i.1) (p i.2)
  let allowed := fun (i : J) x t => admissible F x (Z i x t)
  let S := fun (i : J) x => swept (Span (Z i x) (allowed i x))
  have hZ (i : J) : Curve b (Z i) := three_curve (H _) (H _)
  choose num bound he using fun i : J => strip_charts (P := allowed i) u (hZ i) (adm_test hf (hZ i)) hr
  obtain ⟨B,hB⟩ := Finite.bddAbove_range bound
  refine ⟨Fintype.card (Σ i, Fin (num i)),B,fun x hb => ?_⟩
  have hs (i : J) : S i x ⊆ F x := by
    rintro _ ⟨_,⟨t,_,h,rfl⟩,v,hv,rfl⟩
    exact h.2 _ hv
  refine gather (num := num) (fun i => S i x)
    (fun i => (he i x (fun t ht => ht.1)).increase (hB (mem_range_self i))) hs ?_
  intro z hz
  let d := field x (z 0)
  let τ := (z 0+1)/2
  have h0 := abs_le.mp (hb z hz 0)
  have h1 := abs_le.mp (hb z hz 1)
  have ht : τ ∈ Icc (0:ℝ) 1 := by constructor <;> unfold τ <;> linarith
  have et : axis τ = z 0 := by unfold axis τ; ring
  have ez : ![z 0,z 1] = z := by funext j; fin_cases j <;> rfl
  have H0 : P d (z 1) := by change ![z 0,z 1] ∈ F x; rwa [ez]
  have mk (i j : Fin N) {a e v : ℝ} (eqi : p i d 0 = a) (eqj : p j d 0 = e)
      (hl : a ∈ Icc (-1:ℝ) 1) (hh : e ∈ Icc (-1:ℝ) 1)
      (allv : ∀ s ∈ Ioo (0:ℝ) 1, P d ((1-s)*a+s*e)) (hv : v ∈ Ioo (0:ℝ) 1)
      (ev : (1-v)*a+v*e = z 1) : z ∈ S (i,j) x := by
    let w : Space 3 := ![z 0,a,e]
    have hZw : Z (i,j) x τ = w := by
      change ![axis τ,p i (field x (axis τ)) 0,p j (field x (axis τ)) 0] = _
      rw [et]; change ![z 0,p i d 0,p j d 0] = w; rw [eqi,eqj]
    have active : allowed (i,j) x τ := by
      change admissible F x (Z (i,j) x τ)
      rw [hZw]
      constructor
      · intro k
        fin_cases k
        · exact hb z hz 0
        · exact abs_le.mpr hl
        exact abs_le.mpr hh
      intro s hS
      exact allv s hS
    refine ⟨w,⟨τ,ht,active,hZw⟩,v,hv,?_⟩
    change ![z 0,(1-v)*a+v*e] = z
    rwa [ev]
  rcases rim_or_interval (P := P) (hN d) h1 H0 with h|⟨a,e,ha,he,hal,hel,ht',hevery⟩
  · obtain ⟨i,hi⟩ := number d 0 (hN d) (z 1) h
    refine ⟨(i,i),mk i i hi hi h1 h1 ?_ (by norm_num : (1/2:ℝ) ∈ Ioo 0 1) (by ring)⟩
    intro s _
    rw [show (1-s)*z 1+s*z 1 = z 1 by ring]
    exact H0
  obtain ⟨i,hi⟩ := number d 0 (hN d) _ ha
  obtain ⟨j,hj⟩ := number d 0 (hN d) _ he
  let v := (z 1-a)/(e-a)
  have hpos : 0 < e-a := sub_pos.mpr (ht'.1.trans ht'.2)
  have hv : v ∈ Ioo (0:ℝ) 1 :=
    ⟨div_pos (sub_pos.mpr ht'.1) hpos,(div_lt_one hpos).mpr (by linarith [ht'.2])⟩
  have ev := div_mul_cancel₀ (z 1-a) hpos.ne'
  refine ⟨(i,j),mk i j hi hj hal hel ?_ hv (by unfold v; linarith only [ev,show
    (1-(z 1-a)/(e-a))*a+(z 1-a)/(e-a)*e = a + (z 1-a)/(e-a)*(e-a) by ring])⟩
  intro s hs
  apply hevery
  have hsmall := mul_lt_mul_of_pos_right hs.2 hpos
  exact ⟨by nlinarith [mul_pos hs.1 hpos],by nlinarith⟩
end EAC.ResultI.Count.HP.Uniform.Exact14
end
