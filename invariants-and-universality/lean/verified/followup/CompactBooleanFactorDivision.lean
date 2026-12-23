import Mathlib.Order.CompleteBooleanAlgebra
import Mathlib.Order.Interval.Set.Basic
import Mathlib.Data.Fin.SuccPred

open scoped Classical
namespace InvariantsUniversality.MeasureGeometry.FiniteDivision
variable {B : Type*} [CompleteBooleanAlgebra B]

def eligible (s : ℕ→B) (N n : ℕ) : B := if N≤n then s n else ⊥
def tail (s : ℕ→B) (N : ℕ) : B := ⨆ n, eligible s N n
def first (s : ℕ→B) (N n : ℕ) : B :=
  eligible s N n ⊓ (⨆ m : Fin n, eligible s N m.val)ᶜ
def persistent (s : ℕ→B) : B := ⨅ N, tail s N

theorem first_le (s : ℕ→B) (N n : ℕ) : first s N n≤s n := by
  refine inf_le_left.trans ?_
  by_cases h : N≤n <;> simp [eligible,h]

theorem first_early (s : ℕ→B) {N n : ℕ} (h : n<N) : first s N n=⊥ := by
  simp [first,eligible, Nat.not_le_of_lt h]

theorem first_disjoint_earlier (s : ℕ→B) {N n m : ℕ} (hm : N≤m) (hn : m<n) :
    Disjoint (first s N n) (s m) := by
  apply (le_compl_iff_disjoint_left.mp ?_).symm
  refine inf_le_right.trans (compl_le_compl ?_)
  simpa [eligible,hm] using (le_iSup (fun r : Fin n => eligible s N r.val) ⟨m,hn⟩)

theorem iSup_first (s : ℕ→B) (N : ℕ) : (⨆ n, first s N n)=tail s N := by
  refine le_antisymm (iSup_le fun n => inf_le_left.trans (le_iSup _ n)) (iSup_le ?_)
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    let z : B := ⨆ m : Fin n, eligible s N m.val
    have hz : z≤⨆ m, first s N m := iSup_le fun m => ih m.val m.isLt
    have h₁ : eligible s N n ⊓ z ≤ ⨆ m, first s N m := inf_le_right.trans hz
    have h₂ : eligible s N n ⊓ zᶜ ≤ ⨆ m, first s N m := le_iSup (first s N) n
    have hz' : (eligible s N n ⊓ z) ⊔ (eligible s N n ⊓ zᶜ) = eligible s N n := by
      rw [← inf_sup_left, sup_compl_eq_top, inf_top_eq]
    exact hz' ▸ sup_le h₁ h₂

theorem disjoint_first (s : ℕ→B) (N : ℕ) : Pairwise (fun i j => Disjoint (first s N i) (first s N j)) := by
  intro i j hij
  rcases lt_or_gt_of_ne hij with h|h
  · by_cases hi : N≤i
    · exact (first_disjoint_earlier s hi h).symm.mono_left (first_le s N i)
    · rw [first_early s (Nat.lt_of_not_ge hi)]
      simp
  · by_cases hj : N≤j
    · exact (first_disjoint_earlier s hj h).mono_right (first_le s N j)
    · rw [first_early s (Nat.lt_of_not_ge hj)]
      simp

def occurrence (s : ℕ→B) (d : B) : ℕ→ℕ→B
  | 0, n => d ⊓ first s 0 n
  | k+1, n => ⨆ m, occurrence s d k m ⊓ first s (m+1) n

theorem occurrence_le_source (s : ℕ→B) (d : B) (k n : ℕ) : occurrence s d k n≤d := by
  induction k generalizing n with
  | zero => exact inf_le_left
  | succ k ih => exact iSup_le fun m => inf_le_left.trans (ih m)

theorem occurrence_le_cell (s : ℕ→B) (d : B) (k n : ℕ) : occurrence s d k n≤s n := by
  cases k with
  | zero => exact inf_le_right.trans (first_le s 0 n)
  | succ k => exact iSup_le fun m => inf_le_right.trans (first_le s (m+1) n)

theorem occurrence_cover (s : ℕ→B) {d : B} (hd : d≤persistent s) (k : ℕ) :
    (⨆ n, occurrence s d k n)=d := by
  induction k with
  | zero =>
    simp only [occurrence,←inf_iSup_eq,iSup_first]
    exact inf_eq_left.mpr (hd.trans (iInf_le _ 0))
  | succ k ih =>
    simp only [occurrence]
    rw [iSup_comm]
    simp_rw [←inf_iSup_eq,iSup_first,
      show ∀ m, occurrence s d k m ⊓ tail s (m+1)=occurrence s d k m from
        fun m => inf_eq_left.mpr ((occurrence_le_source s d k m).trans (hd.trans (iInf_le _ (m+1))))]
    exact ih

theorem occurrence_disjoint_row (s : ℕ→B) (d : B) (k : ℕ) :
    Pairwise (fun i j => Disjoint (occurrence s d k i) (occurrence s d k j)) := by
  induction k with
  | zero =>
    intro i j hij
    exact (disjoint_first s 0 hij).mono inf_le_right inf_le_right
  | succ k ih =>
    intro i j hij
    change Disjoint (⨆ m, occurrence s d k m ⊓ first s (m+1) i)
      (⨆ m, occurrence s d k m ⊓ first s (m+1) j)
    rw [disjoint_iff_inf_le,iSup_inf_eq]
    apply iSup_le
    intro m
    rw [inf_iSup_eq]
    apply iSup_le
    intro l
    apply disjoint_iff_inf_le.mp
    by_cases he : m=l
    · subst l
      exact (disjoint_first s (m+1) hij).mono inf_le_right inf_le_right
    · exact (ih he).mono inf_le_left inf_le_left

theorem occurrence_disjoint_col (s : ℕ→B) (d : B) (n : ℕ) :
    Pairwise (fun k l => Disjoint (occurrence s d k n) (occurrence s d l n)) := by
  intro k l hkl
  induction k generalizing l n with
  | zero =>
    cases l with
    | zero => exact False.elim (hkl rfl)
    | succ l =>
      change Disjoint (occurrence s d 0 n) (⨆ m, occurrence s d l m ⊓ first s (m+1) n)
      rw [disjoint_iff_inf_le,inf_iSup_eq]
      apply iSup_le
      intro m
      apply disjoint_iff_inf_le.mp
      by_cases hm : m<n
      · exact (first_disjoint_earlier s (Nat.zero_le m) hm).mono inf_le_right
          (inf_le_left.trans (occurrence_le_cell s d l m))
      · rw [first_early s (Nat.lt_succ_of_le (Nat.le_of_not_gt hm)),inf_bot_eq]
        simp
  | succ k ih =>
    cases l with
    | zero =>
      change Disjoint (⨆ m, occurrence s d k m ⊓ first s (m+1) n) (occurrence s d 0 n)
      rw [disjoint_iff_inf_le,iSup_inf_eq]
      apply iSup_le
      intro m
      apply disjoint_iff_inf_le.mp
      by_cases hm : m<n
      · exact (first_disjoint_earlier s (Nat.zero_le m) hm).symm.mono
          (inf_le_left.trans (occurrence_le_cell s d k m)) inf_le_right
      · rw [first_early s (Nat.lt_succ_of_le (Nat.le_of_not_gt hm)),inf_bot_eq]
        simp
    | succ l =>
      change Disjoint (⨆ m, occurrence s d k m ⊓ first s (m+1) n)
        (⨆ m, occurrence s d l m ⊓ first s (m+1) n)
      rw [disjoint_iff_inf_le,iSup_inf_eq]
      apply iSup_le
      intro m
      rw [inf_iSup_eq]
      apply iSup_le
      intro j
      apply disjoint_iff_inf_le.mp
      rcases lt_trichotomy m j with he|he|he
      · by_cases hn : j<n
        · exact (first_disjoint_earlier s he hn).mono inf_le_right
            (inf_le_left.trans (occurrence_le_cell s d l j))
        · rw [first_early s (Nat.lt_succ_of_le (Nat.le_of_not_gt hn)),inf_bot_eq]
          simp
      · subst j
        exact (ih m (fun h => hkl (congrArg Nat.succ h))).mono inf_le_left inf_le_left
      · by_cases hn : m<n
        · exact (first_disjoint_earlier s he hn).symm.mono
            (inf_le_left.trans (occurrence_le_cell s d k m)) inf_le_right
        · rw [first_early s (Nat.lt_succ_of_le (Nat.le_of_not_gt hn)),inf_bot_eq]
          simp

theorem tail_antitone (s : ℕ→B) : Antitone (tail s) := by
  intro i j hij
  apply iSup_le
  intro n
  by_cases h : j≤n
  · exact (show eligible s j n≤eligible s i n by simp [eligible,h,hij.trans h]).trans
      (le_iSup (eligible s i) n)
  · simp [eligible,h]

theorem iInf_antitone_sup (f g : ℕ→B) (hf : Antitone f) (hg : Antitone g) :
    (⨅ n, f n⊔g n)=(⨅ n, f n)⊔(⨅ n, g n) := by
  refine le_antisymm ?_ (le_iInf (fun n => sup_le_sup (iInf_le _ n) (iInf_le _ n)))
  rw [sup_iInf_eq]
  apply le_iInf
  intro j
  rw [iInf_sup_eq]
  apply le_iInf
  intro i
  exact (iInf_le (fun n => f n⊔g n) (max i j)).trans
    (sup_le_sup (hf (Nat.le_max_left i j)) (hg (Nat.le_max_right i j)))

theorem iSup_fin_succ_local {m : ℕ} (f : Fin (m+1)→B) :
    (⨆ i, f i)=f 0⊔⨆ i : Fin m, f i.succ := by
  apply le_antisymm
  · apply iSup_le
    intro i
    induction i using Fin.cases with
    | zero => exact le_sup_left
    | succ i => exact (le_iSup (fun j : Fin m => f j.succ) i).trans le_sup_right
  · exact sup_le (le_iSup f 0) (iSup_le (fun i => le_iSup f i.succ))

theorem iInf_iSup_antitone_fin {m : ℕ} (f : Fin m→ℕ→B)
    (hf : ∀ i,Antitone (f i)) :
    (⨅ n, ⨆ i, f i n)=(⨆ i, ⨅ n, f i n) := by
  induction m with
  | zero => simp only [iSup_of_empty, iInf_const]
  | succ m ih =>
    simp_rw [iSup_fin_succ_local]
    rw [iInf_antitone_sup _ _ (hf 0)
      (fun a b hab => iSup_le (fun i => (hf i.succ hab).trans (le_iSup (fun i : Fin m => f i.succ a) i))),
      ih (fun i => f i.succ) (fun i => hf i.succ)]

theorem persistent_fin_cover {m : ℕ} (s : Fin m→ℕ→B) {d : B}
    (hd : ∀ n, d≤⨆ i, s i n) : d≤⨆ i, persistent (s i) := by
  simp only [persistent]
  rw [← iInf_iSup_antitone_fin _ (fun i => tail_antitone (s i))]
  apply le_iInf
  intro n
  refine (hd n).trans (iSup_le fun i => ?_)
  exact (show s i n≤tail (s i) n by
    have he : s i n=eligible (s i) n n := by simp [eligible]
    exact he.le.trans (le_iSup (eligible (s i) n) n)).trans (le_iSup (fun j : Fin m => tail (s j) n) i)

def extended {m : ℕ} (f : Fin m→B) (j : ℕ) : B := if h : j<m then f ⟨j,h⟩ else ⊥

theorem iSup_extended {m : ℕ} (f : Fin m→B) : (⨆ j, extended f j)=(⨆ j, f j) := by
  apply le_antisymm
  · apply iSup_le
    intro j
    by_cases h : j<m
    · exact (show extended f j≤f ⟨j,h⟩ by simp [extended,h]).trans (le_iSup f ⟨j,h⟩)
    · simp [extended,h]
  · apply iSup_le
    intro j
    have hj : f j=extended f j.val := by
      cases j with
      | mk j hj => simp [extended,hj]
    exact hj.le.trans (le_iSup (extended f) j.val)

theorem exists_partition_persistent {m : ℕ} (s : Fin m→ℕ→B) {d : B}
    (hd : ∀ n, d≤⨆ i, s i n) :
    ∃ D : Fin m→B,
      (⨆ i, D i)=d ∧ Pairwise (fun i j => Disjoint (D i) (D j)) ∧
      (∀ i, D i≤persistent (s i)) := by
  let e := extended (fun i => persistent (s i))
  let F (n : ℕ) := d⊓first e 0 n
  have hF (i : ℕ) (hi : ¬ i<m) : F i=⊥ := by
    simp [F,first,eligible,e,extended,hi]
  refine ⟨fun i => F i.val,?_,?_,?_⟩
  · have he : (⨆ i : Fin m, F i.val)=(⨆ i, F i) := by
      apply le_antisymm
      · exact iSup_le fun i => le_iSup F i.val
      · apply iSup_le
        intro i
        by_cases hi : i<m
        · exact le_iSup (fun i : Fin m => F i.val) ⟨i,hi⟩
        · rw [hF i hi]
          exact bot_le
    rw [he]
    change (⨆ i, d⊓first e 0 i)=d
    rw [← inf_iSup_eq,iSup_first]
    apply inf_eq_left.mpr
    simp only [tail,eligible,Nat.zero_le,ite_true,e,iSup_extended]
    exact persistent_fin_cover s hd
  · intro i j hij
    exact (disjoint_first e 0 (fun h => hij (Fin.ext h))).mono inf_le_right inf_le_right
  · intro i
    have hi := (show F i.val≤first e 0 i.val from inf_le_right).trans (first_le e 0 i.val)
    simpa [e,extended,i.isLt] using hi

/-- From a finite cover at each input time, cut into persistent colors and
assign all occurrences, with each row exhausting its color and with
mutually exclusive use of each input time. -/
theorem persistent_occurrence_partition {m : ℕ} (s : Fin m→ℕ→B) {d : B}
    (hd : ∀ n, d≤⨆ i, s i n) :
    ∃ (D : Fin m→B) (W : Fin m→ℕ→ℕ→B),
      (⨆ i, D i)=d ∧ Pairwise (fun i j => Disjoint (D i) (D j)) ∧
      (∀ i k, (⨆ n, W i k n)=D i) ∧
      (∀ i k, Pairwise (fun n j => Disjoint (W i k n) (W i k j))) ∧
      (∀ i n, Pairwise (fun k l => Disjoint (W i k n) (W i l n))) ∧
      (∀ i k n, W i k n≤D i⊓s i n) := by
  obtain ⟨D,hD,hdis,hD'⟩ := exists_partition_persistent s hd
  exact ⟨D,fun i => occurrence (s i) (D i),hD,hdis,
    fun i => occurrence_cover (s i) (hD' i),
    fun i => occurrence_disjoint_row (s i) (D i),
    fun i => occurrence_disjoint_col (s i) (D i),
    fun i k n => le_inf (occurrence_le_source (s i) (D i) k n) (occurrence_le_cell (s i) (D i) k n)⟩

#print axioms persistent_occurrence_partition
end InvariantsUniversality.MeasureGeometry.FiniteDivision


open scoped Classical
namespace InvariantsUniversality.MeasureGeometry.FiniteDivision
open Set
variable {B : Type*} [CompleteBooleanAlgebra B]

structure FactorTypes (B : Type*) [CompleteBooleanAlgebra B] where
  Same : B→B→Prop
  equiv : Equivalence Same
  paste : ∀ {ι : Type} (p q : ι→B),
    Pairwise (fun i j => Disjoint (p i) (p j)) →
    Pairwise (fun i j => Disjoint (q i) (q j)) →
    (∀ i, Same (p i) (q i)) → Same (⨆ i,p i) (⨆ i,q i)
  cut : ∀ {a b}, Same a b → ∃ E : Iic a≃o Iic b,∀ x,Same x.val (E x).val

namespace FactorTypes
variable (D : FactorTypes B)

theorem same_sup {a b x y : B} (ha : Disjoint a b) (hb : Disjoint x y)
    (hx : D.Same a x) (hy : D.Same b y) : D.Same (a⊔b) (x⊔y) := by
  let p (flag : Bool) := if flag then a else b
  let q (flag : Bool) := if flag then x else y
  have hp : Pairwise (fun i j => Disjoint (p i) (p j)) := by
    intro i j hij
    cases i <;> cases j <;> simp_all [p,ha.symm]
  have hq : Pairwise (fun i j => Disjoint (q i) (q j)) := by
    intro i j hij
    cases i <;> cases j <;> simp_all [q,hb.symm]
  have h := D.paste p q hp hq (fun i => by cases i <;> simp [p,q,hx,hy])
  simpa [iSup_bool_eq,p,q] using h

def push {a b : B} (E : Iic a≃o Iic b) (x : B) : B :=
  (E ⟨x⊓a,inf_le_right⟩).val

theorem push_le {a b : B} (E : Iic a≃o Iic b) (x : B) : push E x≤b :=
  (E ⟨x⊓a,inf_le_right⟩).property

theorem push_mono {a b : B} (E : Iic a≃o Iic b) : Monotone (push E) := by
  intro x y h
  apply E.monotone
  exact inf_le_inf_right a h

theorem push_subclass {a b : B} (E : Iic a≃o Iic b) (h : ∀ x, D.Same x.val (E x).val)
    {x : B} (hx : x≤a) : D.Same x (push E x) := by
  have e : x⊓a=x := inf_eq_left.mpr hx
  simpa only [push,e] using h ⟨x⊓a,inf_le_right⟩

theorem push_inf {a b : B} (E : Iic a≃o Iic b) (x y : B) :
    push E (x⊓y)=push E x⊓push E y := by
  apply le_antisymm
  · exact le_inf (push_mono E inf_le_left) (push_mono E inf_le_right)
  · let z : Iic b := ⟨push E x⊓push E y,(inf_le_left : push E x⊓push E y≤push E x).trans (push_le E x)⟩
    have e₁ : E.symm z≤⟨x⊓a,inf_le_right⟩ := by
      apply E.le_iff_le.mp
      rw [OrderIso.apply_symm_apply]
      exact inf_le_left
    have e₂ : E.symm z≤⟨y⊓a,inf_le_right⟩ := by
      apply E.le_iff_le.mp
      rw [OrderIso.apply_symm_apply]
      exact inf_le_right
    have e₁' : (E.symm z).val≤x⊓a := e₁
    have e₂' : (E.symm z).val≤y⊓a := e₂
    have ee : E.symm z≤⟨(x⊓y)⊓a,inf_le_right⟩ :=
      le_inf (le_inf (e₁'.trans inf_le_left) (e₂'.trans inf_le_left)) (E.symm z).property
    have he := E.monotone ee
    rw [OrderIso.apply_symm_apply] at he
    exact he

theorem push_bot {a b : B} (E : Iic a≃o Iic b) : push E ⊥=⊥ := by
  apply le_antisymm _ bot_le
  let z : Iic b := ⟨⊥,bot_le⟩
  have h : (⟨⊥⊓a,inf_le_right⟩ : Iic a)≤E.symm z := by
    exact (by simp : (⊥ : B)⊓a≤(E.symm z).val)
  have h' := E.monotone h
  rwa [OrderIso.apply_symm_apply] at h'

theorem push_disjoint {a b x y : B} (E : Iic a≃o Iic b) (h : Disjoint x y) :
    Disjoint (push E x) (push E y) := by
  rw [disjoint_iff_inf_le,←push_inf,(le_antisymm (disjoint_iff_inf_le.1 h) bot_le),push_bot]

theorem push_iSup {ι : Type*} {a b : B} (E : Iic a≃o Iic b) (x : ι→B) :
    push E (⨆ i,x i)=(⨆ i,push E (x i)) := by
  apply le_antisymm _ (iSup_le fun i => push_mono E (le_iSup x i))
  let z : Iic b := ⟨⨆ i,push E (x i),iSup_le fun i => push_le E (x i)⟩
  have hz (i : ι) : (⟨x i⊓a,inf_le_right⟩ : Iic a)≤E.symm z := by
    apply E.le_iff_le.mp
    rw [OrderIso.apply_symm_apply]
    exact le_iSup (fun i => push E (x i)) i
  have u : (⟨(⨆ i,x i)⊓a,inf_le_right⟩ : Iic a)≤E.symm z := by
    change (⨆ i,x i)⊓a≤(E.symm z).val
    rw [iSup_inf_eq]
    exact iSup_le hz
  have v := E.monotone u
  rwa [OrderIso.apply_symm_apply] at v

theorem push_top {a b : B} (E : Iic a≃o Iic b) : push E a=b := by
  apply le_antisymm (push_le E a)
  let z : Iic b := ⟨b,le_rfl⟩
  have hz : E.symm z≤⟨a⊓a,inf_le_right⟩ := by
    change (E.symm z).val≤a⊓a
    rw [inf_idem]
    exact (E.symm z).property
  have h := E.monotone hz
  rwa [OrderIso.apply_symm_apply] at h

theorem push_inverse {a b x : B} (E : Iic a≃o Iic b) (hx : x≤a) :
    push E.symm (push E x)=x := by
  have hd : (⟨push E x⊓b,inf_le_right⟩ : Iic b)=E ⟨x⊓a,inf_le_right⟩ := by
    apply Subtype.ext
    change push E x⊓b=push E x
    exact inf_eq_left.mpr (push_le E x)
  change (E.symm ⟨push E x⊓b,inf_le_right⟩).val=x
  rw [hd,OrderIso.symm_apply_apply]
  exact inf_eq_left.mpr hx

theorem absorb_repeated_copies {a d : B} (hdis : Disjoint a d)
    (c : ℕ→B) (hc : ∀ n,c n≤a) (hpair : Pairwise (fun n m => Disjoint (c n) (c m)))
    (hr : ∀ n,D.Same d (c n)) : D.Same (a⊔d) a := by
  let z := ⨆ n,c n
  let R := a⊓zᶜ
  have hz : z≤a := iSup_le hc
  have hdz : Disjoint d z := hdis.symm.mono_right hz
  let p (n : ℕ) := match n with | 0 => d | k+1 => c k
  have hp : Pairwise (fun n m => Disjoint (p n) (p m)) := by
    intro n m hnm
    cases n <;> cases m
    · exact False.elim (hnm rfl)
    · exact hdis.symm.mono_right (hc _)
    · exact hdis.mono_left (hc _)
    · exact hpair (fun h => hnm (congrArg Nat.succ h))
  have hi : (⨆ n,p n)=d⊔z := by
    apply le_antisymm
    · apply iSup_le
      intro n
      cases n with
      | zero => exact le_sup_left
      | succ n => exact (le_iSup c n).trans le_sup_right
    · exact sup_le (le_iSup p 0) (iSup_le fun n => le_iSup p (n+1))
  have hr' (n : ℕ) : D.Same (p n) (c n) := by
    cases n with
    | zero => exact hr 0
    | succ n => exact D.equiv.trans (D.equiv.symm (hr n)) (hr (n+1))
  have h := D.paste p c hp hpair hr'
  rw [hi] at h
  have hR : Disjoint R z := (le_compl_iff_disjoint_left.mp inf_le_right).symm
  have hR' : Disjoint R (d⊔z) := by
    rw [disjoint_iff_inf_le,inf_sup_left]
    exact sup_le (disjoint_iff_inf_le.1 (hdis.mono_left inf_le_left)) (disjoint_iff_inf_le.1 hR)
  have ha : R⊔z=a := by
    change (a⊓zᶜ)⊔z=a
    calc
      _ = (a⊓zᶜ)⊔(a⊓z) := congrArg (fun w => (a⊓zᶜ)⊔w) (inf_eq_right.mpr hz).symm
      _ = a := by rw [←inf_sup_left,compl_sup_eq_top,inf_top_eq]
  have h := D.same_sup hR' hR (D.equiv.refl R) h
  have hh : R⊔(d⊔z)=a⊔d := by rw [sup_comm d z,←sup_assoc,ha]
  rw [hh,ha] at h
  exact h

end FactorTypes
#print axioms FactorTypes.absorb_repeated_copies
end InvariantsUniversality.MeasureGeometry.FiniteDivision
namespace InvariantsUniversality.MeasureGeometry.FiniteDivision
open Set
open scoped Classical
variable {B : Type*} [CompleteBooleanAlgebra B]
namespace FactorTypes
variable (D : FactorTypes B)

theorem push_subclass_symm {a b : B} (E : Iic a≃o Iic b) (h : ∀ x, D.Same x.val (E x).val)
    {x : B} (hx : x≤b) : D.Same x (push E.symm x) := by
  have hh (u : Iic b) := D.equiv.symm (h (E.symm u))
  have hh' (u : Iic b) : D.Same u.val (E.symm u).val := by
    simpa only [OrderIso.apply_symm_apply] using hh u
  exact D.push_subclass E.symm hh' hx

theorem shift_pieces {r l d : B} (hl : D.Same r l) (hdr : d≤r) (hlr : l≤r)
    (hdis : Disjoint d l) :
    ∃ z : ℕ→B,(∀ n,z n≤r) ∧ Pairwise (fun n m => Disjoint (z n) (z m)) ∧
      (∀ n,D.Same d (z n)) := by
  obtain ⟨E,hE⟩ := D.cut hl
  let z (n : ℕ) := (push E)^[n] d
  have h0 : z 0=d := rfl
  have hs (n : ℕ) : z (n+1)=push E (z n) := Function.iterate_succ_apply' _ _ _
  have hzr (n : ℕ) : z n≤r := by
    cases n with
    | zero => exact hdr
    | succ n => rw [hs]; exact (push_le E _).trans hlr
  have hc (n : ℕ) : D.Same d (z n) := by
    induction n with
    | zero => exact D.equiv.refl d
    | succ n ih =>
      rw [hs]
      exact D.equiv.trans ih (D.push_subclass E hE (hzr n))
  have hp (n m : ℕ) (hne : n≠m) : Disjoint (z n) (z m) := by
    induction n generalizing m with
    | zero =>
      cases m with
      | zero => exact False.elim (hne rfl)
      | succ m => rw [h0,hs]; exact hdis.mono_right (push_le E _)
    | succ n ih =>
      cases m with
      | zero => rw [h0,hs]; exact hdis.symm.mono_left (push_le E _)
      | succ m => rw [hs,hs]; exact push_disjoint E (ih m (fun e => hne (congrArg Nat.succ e)))
  exact ⟨z,hzr,fun {_ _} h => hp _ _ h,hc⟩

theorem absorb_fin_many (a : B) {m : ℕ} (p : Fin m→B)
    (hp : Pairwise (fun i j => Disjoint (p i) (p j))) (ha : ∀ i,Disjoint a (p i))
    (hr : ∀ i, ∃ c : ℕ→B,(∀ n,c n≤a) ∧ Pairwise (fun n k => Disjoint (c n) (c k)) ∧
      ∀ n,D.Same (p i) (c n)) :
    D.Same (a⊔⨆ i,p i) a := by
  induction m generalizing a with
  | zero => simpa using D.equiv.refl a
  | succ m ih =>
    have hpre : D.Same (a⊔p 0) a := by
      obtain ⟨c,hc,hc',hc''⟩ := hr 0
      exact D.absorb_repeated_copies (ha 0) c hc hc' hc''
    have hh := ih (a⊔p 0) (fun i : Fin m => p i.succ)
      (fun {_ _} he => hp (fun q => he (Fin.succ_injective _ q)))
      (fun i => by
        rw [disjoint_iff_inf_le,inf_sup_right]
        exact sup_le (disjoint_iff_inf_le.1 (ha i.succ))
          (disjoint_iff_inf_le.1 (hp (Ne.symm (Fin.succ_ne_zero i)))))
      (fun i => by
        obtain ⟨c,hc,hc',hc''⟩ := hr i.succ
        exact ⟨c,fun j => (hc j).trans le_sup_left,hc',hc''⟩)
    rw [iSup_fin_succ_local,←sup_assoc]
    exact D.equiv.trans hh hpre

set_option maxHeartbeats 1000000 in
theorem absorption_across_finite_partition {r a d : B} {m : ℕ}
    (P : Fin m→B) (hP : (⨆ i,P i)=r) (hPa : ∀ i,D.Same (P i) a)
    (had : Disjoint a d) (z : ℕ→B) (hz : ∀ n,z n≤r)
    (hpz : Pairwise (fun n j => Disjoint (z n) (z j))) (hsz : ∀ n,D.Same d (z n)) :
    D.Same (a⊔d) a := by
  choose E hE using (fun n => D.cut (hsz n))
  let s (i : Fin m) (n : ℕ) := push (E n).symm (P i⊓z n)
  have hcov (n : ℕ) : d≤⨆ i,s i n := by
    change d≤⨆ i,push (E n).symm (P i⊓z n)
    rw [←push_iSup,←iSup_inf_eq,hP,inf_eq_right.mpr (hz n),push_top]
  obtain ⟨L,W,hL,hLd,hW,hWr,hWc,hWl⟩ := persistent_occurrence_partition s hcov
  have hD (i : Fin m) : L i≤d := (le_iSup L i).trans hL.le
  let r0 (i : Fin m) (k n : ℕ) := push (E n) (W i k n)
  have h0 (i k n) : r0 i k n≤z n := push_le (E n) _
  have h1 (i k n) : r0 i k n≤P i := by
    have hh := push_mono (E n) ((hWl i k n).trans inf_le_right)
    change r0 i k n≤push (E n) (push (E n).symm (P i⊓z n)) at hh
    have eq := push_inverse (E n).symm (show P i⊓z n≤z n from inf_le_right)
    rw [OrderIso.symm_symm] at eq
    rw [eq] at hh
    exact hh.trans inf_le_left
  have r1 (i k) : Pairwise (fun n j => Disjoint (r0 i k n) (r0 i k j)) :=
    fun {_ _} h => (hpz h).mono (h0 _ _ _) (h0 _ _ _)
  let c (i : Fin m) (k : ℕ) := ⨆ n,r0 i k n
  have hc (i k) : c i k≤P i := iSup_le (h1 i k)
  have cs (i k) : D.Same (L i) (c i k) := by
    have h := D.paste (W i k) (r0 i k) (hWr i k) (r1 i k)
      (fun n => D.push_subclass (E n) (hE n) (((hWl i k n).trans inf_le_left).trans (hD i)))
    rwa [hW i k] at h
  have cd (i : Fin m) : Pairwise (fun k l => Disjoint (c i k) (c i l)) := by
    intro k l hkl
    change Disjoint (⨆ n,r0 i k n) (⨆ n,r0 i l n)
    rw [disjoint_iff_inf_le,iSup_inf_eq]
    apply iSup_le
    intro n
    rw [inf_iSup_eq]
    apply iSup_le
    intro j
    apply disjoint_iff_inf_le.mp
    by_cases he : n=j
    · subst j
      exact push_disjoint (E n) (hWc i n hkl)
    · exact (hpz he).mono (h0 _ _ _) (h0 _ _ _)
  have hr (i : Fin m) :
    ∃ c : ℕ→B,(∀ n,c n≤a) ∧ Pairwise (fun n k => Disjoint (c n) (c k)) ∧
      ∀ n,D.Same (L i) (c n) := by
    obtain ⟨F,hF⟩ := D.cut (hPa i)
    exact ⟨fun k => push F (c i k),fun k => push_le F _,fun {_ _} h => push_disjoint F (cd i h),
      fun k => D.equiv.trans (cs i k) (D.push_subclass F hF (hc i k))⟩
  have h := D.absorb_fin_many a L hLd (fun i => had.mono_right (hD i)) hr
  rwa [hL] at h

end FactorTypes
#print axioms FactorTypes.shift_pieces
#print axioms FactorTypes.absorption_across_finite_partition
end InvariantsUniversality.MeasureGeometry.FiniteDivision

open scoped Classical
namespace InvariantsUniversality.MeasureGeometry.FiniteDivision
variable {B : Type*} [CompleteBooleanAlgebra B]

def unmatched (g : ℕ→B≃oB) (a b : B) : ℕ→(B×B)
  | 0 => (a,b)
  | n+1 =>
    let x := (unmatched g a b n).1
    let y := (unmatched g a b n).2
    (x ⊓ (x ⊓ (g n).symm y)ᶜ, y ⊓ (g n x ⊓ y)ᶜ)

abbrev leftRest (g : ℕ→B≃oB) (a b : B) (n : ℕ) := (unmatched g a b n).1
abbrev rightRest (g : ℕ→B≃oB) (a b : B) (n : ℕ) := (unmatched g a b n).2
def leftMatched (g : ℕ→B≃oB) (a b : B) (n : ℕ) : B := leftRest g a b n⊓(g n).symm (rightRest g a b n)
def rightMatched (g : ℕ→B≃oB) (a b : B) (n : ℕ) : B := g n (leftRest g a b n)⊓rightRest g a b n

theorem matched_map (g : ℕ→B≃oB) (a b : B) (n : ℕ) :
    g n (leftMatched g a b n)=rightMatched g a b n := by
  rw [leftMatched,rightMatched,OrderIso.map_inf,OrderIso.apply_symm_apply]

theorem matched_decomposes {x c : ℕ→B} (hc : ∀ n,c n≤x n) (hx : ∀ n,x (n+1)=x n⊓(c n)ᶜ) :
    (⨆ n,c n)⊔(⨅ n,x n)=x 0 ∧ Pairwise (fun n m => Disjoint (c n) (c m)) ∧
      Disjoint (⨆ n,c n) (⨅ n,x n) := by
  have ha : Antitone x := antitone_nat_of_succ_le fun n => (hx n).le.trans inf_le_left
  have hAnti (n : ℕ) : Disjoint (c n) (x (n+1)) := by
    rw [hx]
    exact (le_compl_iff_disjoint_left.mp inf_le_right)
  refine ⟨?_,?_,?_⟩
  · apply le_antisymm
    · exact sup_le (iSup_le fun n => (hc n).trans (ha (Nat.zero_le n))) (iInf_le _ 0)
    · let C := ⨆ n,c n
      have hC (n : ℕ) : x 0⊓Cᶜ≤x n := by
        induction n with
        | zero => exact inf_le_left
        | succ n ih =>
          rw [hx]
          exact le_inf ih (inf_le_right.trans (compl_le_compl (le_iSup c n)))
      have hc' : x 0⊓Cᶜ≤⨅ n,x n := le_iInf hC
      have hh : (x 0⊓C)⊔(x 0⊓Cᶜ)=x 0 := by rw [←inf_sup_left,sup_compl_eq_top,inf_top_eq]
      exact hh ▸ sup_le_sup inf_le_right hc'
  · intro n m e
    rcases lt_or_gt_of_ne e with h|h
    · exact (hAnti n).mono_right ((hc m).trans (ha h))
    · exact (hAnti m).symm.mono_left ((hc n).trans (ha h))
  · rw [disjoint_iff_inf_le,iSup_inf_eq]
    refine iSup_le fun n => disjoint_iff_inf_le.mp ?_
    exact (hAnti n).mono_right (iInf_le x (n+1))

/-- Exact residual matching in a complete Boolean algebra along any
countable list of order automorphisms. No Hall hypothesis is inserted. -/
theorem match_partition (g : ℕ→B≃oB) (a b : B) :
    ∃ (u v : B) (p q : ℕ→B),
      (⨆ n,p n)⊔u=a ∧ (⨆ n,q n)⊔v=b ∧
      Pairwise (fun n m => Disjoint (p n) (p m)) ∧ Pairwise (fun n m => Disjoint (q n) (q m)) ∧
      Disjoint (⨆ n,p n) u ∧ Disjoint (⨆ n,q n) v ∧
      (∀ n,g n (p n)=q n) ∧ (∀ n,Disjoint (g n u) v) := by
  let u := ⨅ n,leftRest g a b n
  let v := ⨅ n,rightRest g a b n
  let p := leftMatched g a b
  let q := rightMatched g a b
  have hu := matched_decomposes (x := leftRest g a b) (c := p) (fun _ => inf_le_left) (fun _ => rfl)
  have hv := matched_decomposes (x := rightRest g a b) (c := q) (fun _ => inf_le_right) (fun _ => rfl)
  refine ⟨u,v,p,q,hu.1,hv.1,hu.2.1,hv.2.1,hu.2.2,hv.2.2,matched_map g a b,?_⟩
  intro n
  have hp : Disjoint u (p n) :=
    hu.2.2.symm.mono_right (le_iSup p n)
  have h₁ : Disjoint (g n u) (q n) := by
    have eq := congrArg (g n) (le_antisymm (disjoint_iff_inf_le.1 hp) bot_le)
    rw [OrderIso.map_bot,OrderIso.map_inf,matched_map] at eq
    exact disjoint_iff_inf_le.2 eq.le
  have h₂ : (g n u)⊓v≤q n := inf_le_inf ((g n).monotone (iInf_le (leftRest g a b) n))
    (iInf_le (rightRest g a b) n)
  exact disjoint_iff_inf_le.2 ((le_inf inf_le_left h₂).trans (disjoint_iff_inf_le.1 h₁))

/-- The invariant saturation separates the two greedy remainders;
it uses all words, not only the initial finite generating moves. -/
theorem invariant_saturation (g : ℕ→B≃oB)
    (hm : ∀ n m, ∃ k,∀ x,g n (g m x)=g k x)
    (hi : ∃ n,∀ x,g n x=x)
    (hinv : ∀ n,∃ k,∀ x,g k x=(g n).symm x)
    {u v : B} (hv : ∀ n,Disjoint (g n u) v) :
    ∃ S : B, u≤S ∧ Disjoint S v ∧ ∀ n,g n S=S := by
  let S := ⨆ n,g n u
  obtain ⟨j,hj⟩ := hi
  have hur : u≤S := (hj u).symm.le.trans (le_iSup (fun n => g n u) j)
  have hvr : Disjoint S v := by
    rw [disjoint_iff_inf_le,iSup_inf_eq]
    exact iSup_le fun n => disjoint_iff_inf_le.1 (hv n)
  have hs (n : ℕ) : g n S≤S := by
    rw [show g n S = ⨆ m,g n (g m u) from (g n).map_iSup _]
    apply iSup_le
    intro m
    obtain ⟨k,hk⟩ := hm n m
    exact (hk u).le.trans (le_iSup (fun n => g n u) k)
  refine ⟨S,hur,hvr,fun n => le_antisymm (hs n) ?_⟩
  obtain ⟨k,hk⟩ := hinv n
  have hh := (g n).monotone (hs k)
  rw [hk S,OrderIso.apply_symm_apply] at hh
  exact hh

#print axioms match_partition
#print axioms invariant_saturation
end InvariantsUniversality.MeasureGeometry.FiniteDivision

namespace InvariantsUniversality.MeasureGeometry.FiniteDivision
open Set
open scoped Classical
variable {B : Type*} [CompleteBooleanAlgebra B]
namespace FactorTypes
variable (D : FactorTypes B)

set_option maxHeartbeats 1000000 in
theorem cancel_one_sided {m : ℕ} {r a d : B} (P Q : Fin (m+1)→B)
    (hP : (⨆ i,P i)=r) (hQ : (⨆ i,Q i)=r)
    (hp : Pairwise (fun i j => Disjoint (P i) (P j)))
    (hq : Pairwise (fun i j => Disjoint (Q i) (Q j)))
    (hPe : ∀ i,D.Same (P 0) (P i)) (hQe : ∀ i,D.Same (Q i) (Q 0))
    (h0 : P 0=a⊔d) (hd : Disjoint a d) (ha : D.Same a (Q 0)) :
    D.Same (P 0) (Q 0) := by
  choose F hF using (fun i => D.cut (hPe i))
  let L (i : Fin (m+1)) := if i=0 then a else push (F i) a
  have hL (i) : L i≤P i := by
    by_cases h : i=0
    · subst i
      rw [show L 0=a by simp [L], h0]
      exact le_sup_left
    · simpa [L,h] using push_le (F i) a
  have hl (i) : D.Same a (L i) := by
    by_cases h : i=0
    · simpa [L,h] using D.equiv.refl a
    · have hh : a≤P 0 := h0 ▸ le_sup_left
      simpa [L,h] using D.push_subclass (F i) (hF i) hh
  let s := ⨆ i,L i
  have hsr : s≤r := iSup_le (fun i => (hL i).trans ((le_iSup P i).trans hP.le))
  have hds : Disjoint d s := by
    rw [disjoint_iff_inf_le,inf_iSup_eq]
    apply iSup_le
    intro i
    apply disjoint_iff_inf_le.mp
    by_cases hi : i=0
    · subst i
      simpa [L] using hd.symm
    · exact (hp (Ne.symm hi)).mono (h0 ▸ le_sup_right) (hL i)
  have hls : D.Same s r := by
    have h := D.paste L Q (fun {_ _} h => (hp h).mono (hL _) (hL _)) hq
      (fun i => D.equiv.trans (D.equiv.symm (hl i)) (D.equiv.trans ha (D.equiv.symm (hQe i))))
    rwa [hQ] at h
  have hdr : d≤r := (h0 ▸ le_sup_right).trans ((le_iSup P 0).trans hP.le)
  obtain ⟨z,hz,hzp,hzs⟩ := D.shift_pieces (D.equiv.symm hls) hdr hsr hds
  have h := D.absorption_across_finite_partition Q hQ
    (fun i => D.equiv.trans (hQe i) (D.equiv.symm ha)) hd z hz hzp hzs
  rw [←h0] at h
  exact D.equiv.trans h ha

theorem automorphism_compl (e : B≃oB) (a : B) : e aᶜ=(e a)ᶜ := by
  have h₁ := congrArg e (@inf_compl_eq_bot B _ a)
  rw [OrderIso.map_inf,OrderIso.map_bot] at h₁
  have h₂ := congrArg e (sup_compl_eq_top (x := a))
  rw [OrderIso.map_sup,OrderIso.map_top] at h₂
  have H : IsCompl (e a) (e aᶜ) := ⟨disjoint_iff_inf_le.2 h₁.le, codisjoint_iff_le_sup.2 h₂.ge⟩
  exact H.compl_eq.symm

theorem restrict_partition {m : ℕ} {P : Fin (m+1)→B} (hP : (⨆ i,P i)=⊤)
    (hp : Pairwise (fun i j => Disjoint (P i) (P j))) (S : B) :
    (⨆ i, P i⊓S)=S ∧ Pairwise (fun i j => Disjoint (P i⊓S) (P j⊓S)) :=
  ⟨by rw [←iSup_inf_eq,hP,top_inf_eq],fun {_ _} h => (hp h).mono inf_le_left inf_le_left⟩

set_option maxHeartbeats 1000000 in
theorem sliced_match_division {m : ℕ}
    (P Q : Fin (m+1)→B)
    (hP : (⨆ i,P i)=⊤) (hQ : (⨆ i,Q i)=⊤)
    (hp : Pairwise (fun i j => Disjoint (P i) (P j)))
    (hq : Pairwise (fun i j => Disjoint (Q i) (Q j)))
    (S : B) (hpa : ∀ i,D.Same (P 0⊓S) (P i⊓S)) (hqa : ∀ i,D.Same (Q i⊓S) (Q 0⊓S))
    {u v : B} {p q : ℕ→B}
    (hpl : (⨆ n,p n)⊔u=P 0) (hqr : (⨆ n,q n)⊔v=Q 0)
    (hpd : Pairwise (fun n j => Disjoint (p n) (p j)))
    (hqd : Pairwise (fun n j => Disjoint (q n) (q j)))
    (hdu : Disjoint (⨆ n,p n) u) (hSv : Disjoint S v)
    (hm : ∀ n,D.Same (p n⊓S) (q n⊓S)) :
    D.Same (P 0⊓S) (Q 0⊓S) := by
  have hd₁ := restrict_partition hP hp S
  have hd₂ := restrict_partition hQ hq S
  let a := (⨆ n,p n)⊓S
  let d := u⊓S
  have h0 : P 0⊓S=a⊔d := by
    change P 0⊓S=((⨆ n,p n)⊓S)⊔(u⊓S)
    rw [←inf_sup_right,hpl]
  have hd : Disjoint a d := hdu.mono inf_le_left inf_le_left
  have hQ0 : (⨆ n,q n⊓S)=Q 0⊓S := by
    rw [←iSup_inf_eq,←hqr,inf_sup_right,(le_antisymm (disjoint_iff_inf_le.1 hSv.symm) bot_le),sup_bot_eq]
  have ha := D.paste (fun n => p n⊓S) (fun n => q n⊓S)
    (fun {_ _} h => (hpd h).mono inf_le_left inf_le_left)
    (fun {_ _} h => (hqd h).mono inf_le_left inf_le_left) hm
  rw [←iSup_inf_eq,hQ0] at ha
  exact D.cancel_one_sided (fun i => P i⊓S) (fun i => Q i⊓S) hd₁.1 hd₂.1 hd₁.2 hd₂.2 hpa hqa h0 hd ha

set_option maxHeartbeats 1000000 in
/-- Finite division for complete Boolean factor types. The two actual
equal-sized partitions and generating automorphisms are kept visible. -/
theorem finite_division {m : ℕ}
    (P Q : Fin (m+1)→B)
    (hP : (⨆ i,P i)=⊤) (hQ : (⨆ i,Q i)=⊤)
    (hp : Pairwise (fun i j => Disjoint (P i) (P j)))
    (hq : Pairwise (fun i j => Disjoint (Q i) (Q j)))
    (g : ℕ→B≃oB)
    (hm : ∀ n m, ∃ k,∀ x,g n (g m x)=g k x)
    (hi : ∃ n,∀ x,g n x=x)
    (hinv : ∀ n,∃ k,∀ x,g k x=(g n).symm x)
    (hpres : ∀ n x,D.Same x (g n x))
    (hpl : ∀ i, ∃ n,g n (P 0)=P i)
    (hqr : ∀ i, ∃ n,g n (Q 0)=Q i) :
    D.Same (P 0) (Q 0) := by
  obtain ⟨u,v,p,q,ha,hb,hpd,hqd,hdu,hdv,hqv,huv⟩ := match_partition g (P 0) (Q 0)
  obtain ⟨S,hu,hv,hg⟩ := invariant_saturation g hm hi hinv huv
  have hC (n : ℕ) : g n Sᶜ=Sᶜ := by rw [automorphism_compl,hg]
  have hU : Disjoint Sᶜ u := (le_compl_iff_disjoint_left.mp (by rw [compl_compl]; exact hu))
  have hSlice {t : B} (ht : ∀ n,g n t=t) (T : Fin (m+1)→B)
      (hT : ∀ i,∃ n,g n (T 0)=T i) (i : Fin (m+1)) : D.Same (T 0⊓t) (T i⊓t) := by
    obtain ⟨n,hn⟩ := hT i
    have H := hpres n (T 0⊓t)
    rwa [OrderIso.map_inf,hn,ht] at H
  have hM {t : B} (ht : ∀ n,g n t=t) (n : ℕ) : D.Same (p n⊓t) (q n⊓t) := by
    have H := hpres n (p n⊓t)
    rwa [OrderIso.map_inf,hqv,ht] at H
  have r₁ := D.sliced_match_division P Q hP hQ hp hq S (hSlice hg P hpl)
    (fun i => D.equiv.symm (hSlice hg Q hqr i)) ha hb hpd hqd hdu hv (hM hg)
  have r₂ := D.sliced_match_division Q P hQ hP hq hp Sᶜ (hSlice hC Q hqr)
    (fun i => D.equiv.symm (hSlice hC P hpl i)) hb ha hqd hpd hdv hU
    (fun n => D.equiv.symm (hM hC n))
  have hdis (x : B) : Disjoint (x⊓S) (x⊓Sᶜ) :=
    (le_compl_iff_disjoint_left.mp (le_refl Sᶜ)).mono inf_le_right inf_le_right
  have r := D.same_sup (hdis (P 0)) (hdis (Q 0)) r₁ (D.equiv.symm r₂)
  rwa [←inf_sup_left,←inf_sup_left,sup_compl_eq_top,inf_top_eq,inf_top_eq] at r

end FactorTypes
#print axioms FactorTypes.finite_division
end InvariantsUniversality.MeasureGeometry.FiniteDivision
