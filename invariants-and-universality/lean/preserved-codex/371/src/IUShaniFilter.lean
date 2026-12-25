import Mathlib.Topology.Baire.BaireMeasurable
import Mathlib.Data.Nat.Nth
import Mathlib.Logic.Equiv.List

/-! Canonical-Equivalences.tex, §§3.7.1–2. The filter and its last matrix. -/
open Set Function Filter Topology
namespace InvariantsUniversality.ShaniFilter

abbrev Row := ℕ → Bool
abbrev Mat := ℕ → Row
abbrev Rows := Finset ℕ

section Base
variable {V I L : Type} {d : I → V} {M : ℕ → I → Bool}
  {e : L → V} {N : ℕ → L → Bool} {J K : Rows}

def S (d : I → V) (M : ℕ → I → Bool) (j : ℕ) := d '' {i | M j i = true}
def B (d : I → V) (M : ℕ → I → Bool) (J : Rows) :=
  range d \ ⋃ j ∈ J, S d M j

lemma shrink (h : J ⊆ K) : B d M K ⊆ B d M J :=
  sdiff_subset_sdiff_right (iUnion₂_mono' fun j hj => ⟨j, h hj, Subset.rfl⟩)

def F (d : I → V) (M : ℕ → I → Bool) : Filter V where
  sets := {t | ∃ J, B d M J ⊆ t}
  univ_sets := ⟨∅, subset_univ _⟩
  sets_of_superset := fun ⟨J,h⟩ g => ⟨J,h.trans g⟩
  inter_sets := fun ⟨J,h⟩ ⟨K,g⟩ => ⟨J ∪ K, subset_inter
    ((shrink Finset.subset_union_left).trans h) ((shrink Finset.subset_union_right).trans g)⟩

theorem improper_iff : F d M = ⊥ ↔ ∃ J, B d M J = ∅ := by
  rw [← empty_mem_iff_bot]
  change (∃ J, B d M J ⊆ ∅) ↔ _
  simp

lemma refine_iff : F d M ≤ F e N ↔ ∀ J, ∃ K, B d M K ⊆ B e N J := by
  constructor
  · exact fun h J => h (show B e N J ∈ F e N from ⟨J, Subset.rfl⟩)
  · rintro h _ ⟨J,hJ⟩
    obtain ⟨K,hK⟩ := h J
    exact ⟨K,hK.trans hJ⟩

theorem compare_iff : F d M = F e N ↔
    (∀ J, ∃ K, B d M K ⊆ B e N J) ∧ (∀ K, ∃ J, B e N J ⊆ B d M K) := by
  rw [le_antisymm_iff, refine_iff, refine_iff]

/-- Repeated values must have the same incidence in every row. -/
def Consistent (d : I → V) (M : ℕ → I → Bool) :=
  ∀ i k, d i = d k → ∀ j, M j i = M j k

lemma rigid (h : Injective d) : Consistent d M :=
  fun _ _ eq j => congrArg (M j) (h eq)

lemma selected (h : Consistent d M) (i : I) (j : ℕ) : d i ∈ S d M j ↔ M j i = true := by
  constructor
  · rintro ⟨k,hk,eq⟩
    exact (h i k eq.symm j).trans hk
  · exact fun hi => ⟨i,hi,rfl⟩

def Live (M : ℕ → I → Bool) (J : Rows) (i : I) := ∀ j ∈ J, M j i = false

lemma survives (h : Consistent d M) (i : I) : d i ∈ B d M J ↔ Live M J i := by
  simp [B, selected h, Live]

theorem incidence (h : Consistent d M) (g : Consistent e N) :
    B d M J ⊆ B e N K ↔ ∀ i, Live M J i → ∃ k, Live N K k ∧ d i = e k := by
  constructor
  · intro sub i hi
    have ht := sub ((survives h i).mpr hi)
    obtain ⟨k,hk⟩ := ht.1
    exact ⟨k,(survives g k).mp (hk.symm ▸ ht),hk.symm⟩
  · rintro sub v hv
    obtain ⟨i,rfl⟩ := hv.1
    obtain ⟨k,hk,eq⟩ := sub i ((survives h i).mp hv)
    exact eq.symm ▸ (survives g k).mpr hk

/-- The index type L may even be empty. The range condition below retains exactly the zeros. -/
def tailM (M : ℕ → I → Bool) (r : L → I) := fun j i => M (j+1) (r i)

variable {r : L → I}
theorem delete_base (hd : Injective d) (hr : range r = {i | M 0 i = false}) (J : Rows) :
    B (d ∘ r) (tailM M r) J = B d M (insert 0 (J.image Nat.succ)) := by
  have ht : Consistent (d ∘ r) (tailM M r) :=
    fun _ _ eq j => congrArg (M (j+1)) (hd eq)
  have key (k : L) : d (r k) ∈ B d M (insert 0 (J.image Nat.succ)) ↔
      Live (tailM M r) J k := by
    have hk : M 0 (r k) = false := hr.subset (mem_range_self k)
    simp [survives (rigid hd), Live, tailM, hk]
  ext v
  constructor
  · intro hv
    obtain ⟨k,rfl⟩ := hv.1
    exact (key k).mpr ((survives ht k).mp hv)
  · intro hv
    obtain ⟨i,rfl⟩ := hv.1
    have hi := (survives (rigid hd) i).mp hv 0 (Finset.mem_insert_self ..)
    obtain ⟨k,rfl⟩ := show i ∈ range r by rw [hr]; exact hi
    exact (survives ht k).mpr ((key k).mp hv)

theorem delete_exact (hd : Injective d) (hr : range r = {i | M 0 i = false}) :
    range (B (d ∘ r) (tailM M r)) = range (fun J => B d M (insert 0 J)) ∧
    F (d ∘ r) (tailM M r) = F d M := by
  have back (J : Rows) :
      B (d ∘ r) (tailM M r) ((J.erase 0).image Nat.pred) = B d M (insert 0 J) := by
    rw [delete_base hd hr]
    congr 1
    rw [Finset.image_image, Finset.image_congr (f := Nat.succ ∘ Nat.pred) (g := id)
      (fun i hi => Nat.succ_pred_eq_of_pos (Nat.pos_of_ne_zero (Finset.mem_erase.mp hi).1)),
      Finset.image_id, Finset.insert_erase_eq_insert]
  constructor
  · apply Subset.antisymm
    · rintro _ ⟨J,rfl⟩
      exact ⟨J.image Nat.succ, (delete_base hd hr J).symm⟩
    · rintro _ ⟨J,rfl⟩
      exact ⟨_,back J⟩
  · apply compare_iff.mpr
    constructor
    · intro J
      exact ⟨(J.erase 0).image Nat.pred, (back J).subset.trans (shrink (Finset.subset_insert ..))⟩
    · intro J
      exact ⟨_,(delete_base hd hr J).symm.subset⟩
end Base

section Replacement
variable {V : Type} {d e : ℕ → V} {M N : Mat} {A J K : Rows}

def Hits (M : Mat) (A J : Rows) := ∀ i ∈ A, ∃ j ∈ J, M j i = true

lemma replace_sub (h : Consistent d M) (g : Consistent e N)
    (same : ∀ i ∉ A, d i = e i ∧ ∀ j, M j i = N j i)
    (hit : Hits M A J) (sub : J ⊆ K) : B d M K ⊆ B e N K := by
  apply (incidence h g).mpr
  intro i hi
  have out : i ∉ A := by
    intro ha
    obtain ⟨j,hj,hij⟩ := hit i ha
    exact Bool.noConfusion ((hi j (sub hj)).symm.trans hij)
  exact ⟨i, fun j hj => (same i out).2 j ▸ hi j hj, (same i out).1⟩

theorem replace_finite (h : Consistent d M) (g : Consistent e N)
    (same : ∀ i ∉ A, d i = e i ∧ ∀ j, M j i = N j i)
    (left : Hits M A J) (right : Hits N A K) :
    (∀ L, J ∪ K ⊆ L → B d M L = B e N L) ∧ F d M = F e N := by
  have eq (L) (sub : J ∪ K ⊆ L) : B d M L = B e N L :=
    Subset.antisymm (replace_sub h g same left (Finset.subset_union_left.trans sub))
      (replace_sub g h (fun i hi => ⟨(same i hi).1.symm,fun j => ((same i hi).2 j).symm⟩)
        right (Finset.subset_union_right.trans sub))
  refine ⟨eq, compare_iff.mpr ⟨fun L => ⟨J ∪ K ∪ L, ?_⟩, fun L => ⟨J ∪ K ∪ L, ?_⟩⟩⟩
  · exact (eq _ Finset.subset_union_left).subset.trans (shrink Finset.subset_union_right)
  · exact (eq _ Finset.subset_union_left).symm.subset.trans (shrink Finset.subset_union_right)
end Replacement

/- n counts the levels below a. The printed height is n+2. -/
abbrev P (n : ℕ) := Fin n → Mat
abbrev Value : ℕ → Type
  | 0 => Row
  | n+1 => Set (Value n)

def lower : (n : ℕ) → P n → Mat → ℕ → Value n
  | 0, _, a => a
  | n+1, p, a => S (lower n (fun i => p i.castSucc) (p (Fin.last n))) a

def Legal (a M : Mat) :=
  (∀ j, ∃ i, M j i = true) ∧ (∀ i, ∃ j, M j i = true) ∧ Consistent a M

def Valid : (n : ℕ) → P n → Mat → Prop
  | 0, _, _ => True
  | n+1, p, a => Valid n (fun i => p i.castSucc) (p (Fin.last n)) ∧ Legal (p (Fin.last n)) a

variable {n : ℕ} {p : P n} {a b M N : Mat}

lemma row_ext {V : Type} {d : ℕ → V} (h : Consistent d M) (i k : ℕ) :
    S d M i = S d M k ↔ M i = M k := by
  constructor
  · intro eq
    funext j
    have hh := (selected h j i).symm.trans ((iff_of_eq (congrArg (d j ∈ ·) eq)).trans
      (selected h j k))
    exact Bool.eq_iff_iff.mpr hh
  · intro eq
    simp [S,eq]

theorem raw_eq (v : Valid n p a) (i k : ℕ) : lower n p a i = lower n p a k ↔ a i = a k := by
  induction n generalizing a i k with
  | zero => rfl
  | succ n ih =>
    rw [Valid] at v
    rw [lower]
    exact row_ext (fun u w e => v.2.2.2 u w ((ih v.1 u w).mp e)) i k

lemma consistent (v : Valid n p a) (w : Legal a M) : Consistent (lower n p a) M :=
  fun i k eq => w.2.2 i k ((raw_eq v i k).mp eq)

lemma restrict_lower (p : P n) (a : Mat) (r : ℕ → ℕ) :
    lower n p (a ∘ r) = lower n p a ∘ r := by
  cases n <;> rfl

theorem split_zero (hd : Injective (lower n p a)) (hz : {i | M 0 i = false}.Infinite) :
    ∃ r : ℕ → ℕ, StrictMono r ∧ range r = {i | M 0 i = false} ∧
      range (B (lower n p (a ∘ r)) (tailM M r)) =
        range (fun J => B (lower n p a) M (insert 0 J)) ∧
      F (lower n p (a ∘ r)) (tailM M r) = F (lower n p a) M := by
  refine ⟨Nat.nth (fun i => M 0 i = false), Nat.nth_strictMono hz,
    Nat.range_nth_of_infinite hz, ?_⟩
  rw [restrict_lower]
  exact delete_exact hd (Nat.range_nth_of_infinite hz)

theorem replace_rows (va : Valid n p a) (vb : Valid n p b) (h : Legal a M) (g : Legal b N)
    (A : Rows) (same : ∀ i ∉ A, a i = b i ∧ ∀ j, M j i = N j i) :
    (∃ J, Hits M A J ∧ Hits N A J ∧ ∀ K, J ⊆ K →
      B (lower n p a) M K = B (lower n p b) N K) ∧ F (lower n p a) M = F (lower n p b) N := by
  obtain ⟨f,hf⟩ := Classical.axiomOfChoice h.2.1
  obtain ⟨g',hg⟩ := Classical.axiomOfChoice g.2.1
  let J := A.image f ∪ A.image g'
  have l : Hits M A J := fun i hi => ⟨_,Finset.mem_union_left _ (Finset.mem_image_of_mem f hi),hf i⟩
  have r : Hits N A J := fun i hi => ⟨_,Finset.mem_union_right _ (Finset.mem_image_of_mem g' hi),hg i⟩
  have agree (i) (hi : i ∉ A) : lower n p a i = lower n p b i := by
    have e := (same i hi).1
    cases n <;> simp [lower,S,e]
  have t := replace_finite (consistent va h) (consistent vb g)
    (fun i hi => ⟨agree i hi,(same i hi).2⟩) l r
  exact ⟨⟨_,l,r,by simpa using t.1⟩,t.2⟩

abbrev X (n : ℕ) := {x : P n × Mat × Mat // Valid n x.1 x.2.1 ∧ Legal x.2.1 x.2.2}
def d (x : X n) := lower n x.val.1 x.val.2.1
def lastM (x : X n) := x.val.2.2
def E (x y : X n) := F (d x) (lastM x) = F (d y) (lastM y)
def Sh (x y : X n) := range (S (d x) (lastM x)) = range (S (d y) (lastM y))

theorem equiv_E : Equivalence (@E n) := ⟨fun _ => rfl, Eq.symm, Eq.trans⟩

def Matches (x y : X n) := ∀ J, ∃ K, ∀ i, Live (lastM x) K i →
  ∃ k, Live (lastM y) J k ∧ d x i = d y k

theorem E_iff (x y : X n) : E x y ↔ Matches x y ∧ Matches y x := by
  have c (z : X n) : Consistent (d z) (lastM z) := consistent z.property.1 z.property.2
  simp_rw [E, compare_iff, incidence (c _) (c _), Matches]

lemma recover (x : X n) : ⋃₀ range (S (d x) (lastM x)) = range (d x) := by
  ext v
  constructor
  · rintro ⟨_,⟨j,rfl⟩,i,_,rfl⟩
    exact mem_range_self _
  · rintro ⟨i,rfl⟩
    obtain ⟨j,hj⟩ := x.property.2.2.1 i
    exact ⟨_,mem_range_self j,i,hj,rfl⟩

lemma top_le {x y : X n} (h : Sh x y) : F (d x) (lastM x) ≤ F (d y) (lastM y) := by
  have hr := (recover x).symm.trans ((congrArg sUnion h).trans (recover y))
  have chooseRow (j : ℕ) : ∃ k, S (d x) (lastM x) k = S (d y) (lastM y) j :=
    h.symm.subset (mem_range_self j)
  obtain ⟨f,hf⟩ := Classical.axiomOfChoice chooseRow
  apply refine_iff.mpr
  intro J
  refine ⟨J.image f, ?_⟩
  simp [B,hr,hf]

theorem extends_Sh {x y : X n} (h : Sh x y) : E x y :=
  le_antisymm (top_le h) (top_le (x := y) (y := x) (Eq.symm h))

section Borel
variable {T : Type} [MeasurableSpace T]

lemma selected_borel {V : Type} {u v : T → ℕ → V} {a b : T → Mat}
    (eq : ∀ i k, Measurable fun t => u t i = v t k)
    (ha : Measurable a) (hb : Measurable b) (j l : ℕ) :
    Measurable fun t => S (u t) (a t) j ⊆ S (v t) (b t) l := by
  have test (t) : S (u t) (a t) j ⊆ S (v t) (b t) l ↔
      ∀ i, a t j i = true → ∃ k, b t l k = true ∧ u t i = v t k := by
    constructor
    · intro sub i hi
      obtain ⟨k,hk,h⟩ := sub ⟨i,hi,rfl⟩
      exact ⟨k,hk,h.symm⟩
    · rintro sub _ ⟨i,hi,rfl⟩
      obtain ⟨k,hk,h⟩ := sub i hi
      exact ⟨k,hk,h.symm⟩
  simp_rw [test]
  exact .forall fun i => (ha.eval.eval.eq_const true).imp
    (.exists fun k => (hb.eval.eval.eq_const true).and (eq i k))

/-- Equality across two arbitrary prefixes, recursively through the actual selected sets. -/
theorem lower_borel {p q : T → P n} {a b : T → Mat}
    (hp : Measurable p) (hq : Measurable q) (ha : Measurable a) (hb : Measurable b)
    (i k : ℕ) : Measurable fun t => lower n (p t) (a t) i = lower n (q t) (b t) k := by
  induction n generalizing a b i k with
  | zero =>
    simp only [lower]
    exact ha.eval.eq hb.eval
  | succ n ih =>
    have sub {p q : T → P (n+1)} {a b : T → Mat}
        (hp : Measurable p) (hq : Measurable q) (ha : Measurable a) (hb : Measurable b)
        (j l : ℕ) : Measurable fun t =>
          lower (n+1) (p t) (a t) j ⊆ lower (n+1) (q t) (b t) l := by
      simp only [lower]
      apply selected_borel _ ha hb
      exact ih (.of_eval fun _ => hp.eval) (.of_eval fun _ => hq.eval) hp.eval hq.eval
    simp_rw [lower, Set.Subset.antisymm_iff]
    exact (sub hp hq ha hb i k).and (sub hq hp hb ha k i)

lemma live_borel {m : T → Mat} (hm : Measurable m) (J : Rows) (i : ℕ) :
    Measurable fun t => Live (m t) J i :=
  .forall fun _ => measurable_const.imp (hm.eval.eval.eq_const false)

lemma base_borel {x y : T → X n} (hx : Measurable x) (hy : Measurable y) (J K : Rows) :
    Measurable fun t => B (d (x t)) (lastM (x t)) J ⊆ B (d (y t)) (lastM (y t)) K := by
  have c (z : X n) : Consistent (d z) (lastM z) := consistent z.property.1 z.property.2
  have mx := measurable_subtype_coe.comp hx
  have my := measurable_subtype_coe.comp hy
  simp_rw [incidence (c _) (c _)]
  exact .forall fun i => (live_borel mx.snd.snd J i).imp (.exists fun k =>
    (live_borel my.snd.snd K k).and (lower_borel mx.fst my.fst mx.snd.fst my.snd.fst i k))

lemma legal_borel {a m : T → Mat} (ha : Measurable a) (hm : Measurable m) :
    Measurable fun t => Legal (a t) (m t) :=
  .and (.forall fun _ => .exists fun _ => hm.eval.eval.eq_const true)
    (.and (.forall fun _ => .exists fun _ => hm.eval.eval.eq_const true)
      (.forall fun _ => .forall fun _ => (ha.eval.eq ha.eval).imp
        (.forall fun _ => hm.eval.eval.eq hm.eval.eval)))

lemma valid_borel {p : T → P n} {a : T → Mat} (hp : Measurable p) (ha : Measurable a) :
    Measurable fun t => Valid n (p t) (a t) := by
  induction n generalizing a with
  | zero => exact measurable_const
  | succ n ih =>
    simp only [Valid]
    exact (ih (.of_eval fun _ => hp.eval) hp.eval).and (legal_borel hp.eval ha)

local instance : BorelSpace (P n) := Pi.borelSpace (X := fun _ : Fin n => Mat)
local instance : BorelSpace (P n × Mat × Mat) := Prod.borelSpace
local instance : BorelSpace (X n) := Subtype.borelSpace _

theorem borel_X : @MeasurableSet _ (borel (P n × Mat × Mat))
    {x | Valid n x.1 x.2.1 ∧ Legal x.2.1 x.2.2} := by
  rw [← BorelSpace.measurable_eq]
  exact ((valid_borel measurable_fst measurable_snd.fst).and
    (legal_borel measurable_snd.fst measurable_snd.snd)).setOf

theorem borel_E : @MeasurableSet _ (borel (X n × X n)) {z | E z.1 z.2} := by
  apply prod_le_borel_prod
  simp_rw [E, compare_iff]
  exact Measurable.setOf <| Measurable.and
    (.forall fun J => .exists fun K => base_borel measurable_fst measurable_snd K J)
    (.forall fun K => .exists fun J => base_borel measurable_snd measurable_fst J K)
end Borel

def Escape (J : Rows) := {z : Mat × Mat | ∃ i, z.1 0 i = true ∧ Live z.2 J i}

theorem escape_open (J : Rows) : IsOpen (Escape J) := by
  unfold Escape Live
  rw [ofPred_exists]
  apply isOpen_iUnion
  intro i
  rw [ofPred_and]
  refine IsOpen.inter (isOpen_discrete ({true} : Set Bool) |>.preimage
    (show Continuous (fun z : Mat × Mat => z.1 0 i) by fun_prop)) ?_
  simp_rw [ofPred_forall]
  apply isOpen_biInter_finset
  intro j _
  exact (isOpen_discrete ({false} : Set Bool)).preimage
    (show Continuous (fun z : Mat × Mat => z.2 j i) by fun_prop)

theorem escape_dense (J : Rows) : Dense (Escape J) := by
  rintro ⟨M,N⟩
  let f (m : Mat) (b : Bool) (k : ℕ) : Mat := fun j i => if i = k then b else m j i
  have tend (m b) : Tendsto (f m b) atTop (𝓝 m) := by
    refine tendsto_pi_nhds.mpr fun j => tendsto_pi_nhds.mpr fun i => ?_
    exact tendsto_const_nhds.congr' ((eventually_gt_atTop i).mono fun k hk =>
      (ite_eq_right (ne_of_lt hk)).symm)
  apply mem_closure_of_tendsto ((tend M true).prodMk_nhds (tend N false))
  exact Eventually.of_forall fun k => ⟨k, by simp [f], by simp [Live,f]⟩

theorem separate {V : Type} {u : ℕ → V} (hu : Injective u) :
    ∀ᶠ z : Mat × Mat in residual (Mat × Mat),
      range u \ S u z.1 0 ∈ F u z.1 ∧ range u \ S u z.1 0 ∉ F u z.2 := by
  have h : ∀ᶠ z : Mat × Mat in residual (Mat × Mat), ∀ J, z ∈ Escape J :=
    eventually_countable_forall.mpr fun J => residual_of_dense_open (escape_open J) (escape_dense J)
  filter_upwards [h] with z hz
  refine ⟨⟨{0}, by simp [B]⟩, ?_⟩
  rintro ⟨J,hJ⟩
  obtain ⟨i,hi,live⟩ := hz J
  exact (hJ ((survives (rigid hu) i).mpr live)).2 ⟨i,hi,rfl⟩

def Good (m : Mat) :=
  (∀ j, ∃ i, m j i = true) ∧ (∀ i, ∃ j, m j i = true) ∧ Injective m

/-- Preserve a growing square. Give each row its own fresh column and cover old columns. -/
lemma good_dense : Dense {m | Good m} := by
  intro m
  let f (k : ℕ) : Mat := fun j i =>
    if i < k then (if j < k then m j i else decide (j = k)) else decide (i = k+j)
  have lim : Tendsto f atTop (𝓝 m) := by
    refine tendsto_pi_nhds.mpr fun j => tendsto_pi_nhds.mpr fun i => tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop i, eventually_gt_atTop j] with k hi hj
    simp [f,hi,hj]
  apply mem_closure_of_tendsto lim
  apply Eventually.of_forall
  intro k
  have diag (j l) : f k j (k+l) = true ↔ l = j := by simp [f]
  refine ⟨fun j => ⟨_,(diag j j).mpr rfl⟩, ?_, ?_⟩
  · intro i
    by_cases h : i < k
    · exact ⟨k,by simp [f,h]⟩
    · exact ⟨i-k,by simp [f,h,Nat.add_sub_of_le (le_of_not_gt h)]⟩
  · intro j l eq
    exact (diag l j).mp (eq ▸ (diag j j).mpr rfl)

lemma good_generic : ∀ᶠ m in residual Mat, Good m := by
  refine Eventually.and (eventually_countable_forall.mpr fun j => residual_of_dense_open ?_
    (good_dense.mono fun _ h => h.1 j)) (Eventually.and
    (eventually_countable_forall.mpr fun i => residual_of_dense_open ?_
      (good_dense.mono fun _ h => h.2.1 i)) ?_)
  · rw [ofPred_exists]
    exact isOpen_iUnion fun i => (isOpen_discrete ({true} : Set Bool)).preimage
      (show Continuous (fun m : Mat => m j i) by fun_prop)
  · rw [ofPred_exists]
    exact isOpen_iUnion fun j => (isOpen_discrete ({true} : Set Bool)).preimage
      (show Continuous (fun m : Mat => m j i) by fun_prop)
  · have h : ∀ᶠ m in residual Mat, ∀ i j, i ≠ j → m i ≠ m j := by
      refine eventually_countable_forall.mpr fun i => eventually_countable_forall.mpr fun j => ?_
      by_cases e : i = j
      · exact Eventually.of_forall fun _ ne => (ne e).elim
      · exact (show ∀ᶠ m in residual Mat, m i ≠ m j from residual_of_dense_open
          (isOpen_ne_fun (continuous_apply i) (continuous_apply j))
          (good_dense.mono fun _ g => g.2.2.ne e)).mono fun _ h _ => h
    exact h.mono fun _ h _ _ eq => by_contra fun ne => h _ _ ne eq

lemma Good.legal (hm : Good M) (ha : Injective a) : Legal a M :=
  ⟨hm.1,hm.2.1,rigid ha⟩

lemma good_valid (hp : ∀ i, Good (p i)) (ha : Good a) : Valid n p a := by
  induction n generalizing a with
  | zero => trivial
  | succ n ih =>
    rw [Valid]
    exact ⟨ih (fun i => hp i.castSucc) (hp _), ha.legal (hp _).2.2⟩

lemma proj_good {T : Type} [TopologicalSpace T] {f : T → Mat}
    (c : Continuous f) (o : IsOpenMap f) : ∀ᶠ t in residual T, Good (f t) :=
  (tendsto_residual_of_isOpenMap c o).eventually good_generic

lemma generic_prefix {T : Type} [TopologicalSpace T] :
    ∀ᶠ z : P n × T in residual (P n × T), ∀ i, Good (z.1 i) :=
  eventually_countable_forall.mpr fun i => proj_good ((continuous_apply i).comp continuous_fst)
    ((isOpenMap_eval i).comp isOpenMap_fst)

theorem generic_lower :
    ∀ᶠ z : P n × Mat in residual (P n × Mat),
      Valid n z.1 z.2 ∧ Injective (lower n z.1 z.2) := by
  filter_upwards [generic_prefix,proj_good continuous_snd isOpenMap_snd] with z h g
  exact ⟨good_valid h g,fun i k e => g.2.2 ((raw_eq (good_valid h g) i k).mp e)⟩

theorem generic_X : ∀ᶠ z : P n × Mat × Mat in residual (P n × Mat × Mat),
    Valid n z.1 z.2.1 ∧ Legal z.2.1 z.2.2 := by
  filter_upwards [generic_prefix,proj_good continuous_snd.fst (isOpenMap_fst.comp isOpenMap_snd),
    proj_good continuous_snd.snd (isOpenMap_snd.comp isOpenMap_snd)] with z h g w
  exact ⟨good_valid h g,w.legal g.2.2⟩

theorem generic_pair (v : Valid n p a) (hd : Injective (lower n p a)) :
    ∀ᶠ z : Mat × Mat in residual (Mat × Mat), Legal a z.1 ∧ Legal a z.2 ∧
      F (lower n p a) z.1 ≠ F (lower n p a) z.2 := by
  have ha : Injective a := fun i j h => hd ((raw_eq v i j).mpr h)
  filter_upwards [proj_good continuous_fst isOpenMap_fst, proj_good continuous_snd isOpenMap_snd,
    separate hd] with z g h s
  exact ⟨g.legal ha,h.legal ha,fun e => s.2 (e ▸ s.1)⟩

end InvariantsUniversality.ShaniFilter
