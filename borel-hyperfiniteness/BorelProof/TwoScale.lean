module

public import BorelProof.Exhaustion
public import Mathlib.Tactic.Choose

/-!
# Barriers, monotone guards and the two-scale criterion
-/

/-! ## Barrier -/

@[expose] public section
noncomputable section
namespace Weiss

open Classical Set

open scoped Pointwise

variable {G X : Type*} [Group G] [MulAction G X]
variable {S T U L : Set G} {A B Y : Set X} {x y z : X} {D M : ℕ}

variable {J : Type*} {V W : J → Set X}

def localS (S : Set G) (D : ℕ) := S ^ (D + 2)
def localT (L T : Set G) := L * T * L * T * L
def enlarged (L T : Set G) (D M : ℕ) := max D (T.ncard * L.ncard ^ 2 * M)

theorem Test.localS (hs : Test S) (D : ℕ) : Test (Weiss.localS S D) := hs.pow _

theorem Test.localT (hl : Test L) (ht : Test T) : Test (Weiss.localT L T) := by
  unfold Weiss.localT
  rw [mul_assoc L T L, mul_assoc L (T * L) T]
  exact hl.sandwich (ht.sandwich hl)

theorem Test.size (ht : Test T) : 1 ≤ T.ncard :=
  (ncard_pos ht.fin).mpr ⟨1, ht.one⟩

theorem enlarged_single (hl : Test L) (ht : Test T) (D M : ℕ) :
    max D (L.ncard * M) ≤ enlarged L T D M := by
  apply max_le_max_left
  apply Nat.mul_le_mul_right
  rw [sq]
  exact le_trans (Nat.le_mul_of_pos_left _ hl.size)
    (Nat.le_mul_of_pos_left _ ht.size)

def collar (L T : Set G) (A B : Set X) : Set X := tube L B \ tube T A

theorem Small.collar_bound (ha : Small T A D) (hl : Test L) (ht : Test T)
    (hb : Small (localT L T) B M) :
    Small T (A ∪ collar L T A B) (enlarged L T D M) := by
  have hnew : Small T (collar L T A B) (L.ncard * M) := by
    refine hb.lift hl.fin ?_ fun _ h => h.1
    intro a b u v ax by' e
    exact (((((by'.symm hl).comp e).comp ax).comp (ht.refl a)).comp (hl.refl a))
  have hsep : ∀ x ∈ A, ∀ y ∈ collar L T A B, ¬ Step T x y :=
    fun x hx _ hy e => hy.2 ⟨x, hx, e⟩
  exact (ha.separated_union hnew ht hsep).weaken (enlarged_single hl ht D M)

theorem Small.tube_collar (ha : Small S (tube T A) D) (hs : Test S) (ht : Test T)
    (hb : Small (localT (localS S D) T) B M) :
    Small S (tube T (A ∪ collar (localS S D) T A B)) (enlarged (localS S D) T D M) := by
  let L := localS S D
  have hl := hs.localS D
  have hsub : tube T (collar L T A B) ⊆ tube (T * L) B := by
    rw [tube_mul]
    exact tube_mono (Subset.refl _) (fun _ h => h.1)
  have hnew : Small L (tube T (collar L T A B)) ((T * L).ncard * M) := by
    refine hb.lift (ht.fin.mul hl.fin) ?_ hsub
    intro a b x y ax by' e
    obtain ⟨u, au, ux⟩ := step_mul.mp ax
    obtain ⟨v, bv, vy⟩ := step_mul.mp by'
    exact (((((bv.symm hl).comp (vy.symm ht)).comp e).comp ux).comp au)
  rw [tube_union]
  apply (ha.shortcut hs hnew).weaken
  apply max_le_max_left
  calc
    L.ncard * ((T * L).ncard * M) ≤ L.ncard * ((T.ncard * L.ncard) * M) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (ncard_mul_le ht.fin hl.fin))
    _ = T.ncard * L.ncard ^ 2 * M := by rw [sq]; ac_rfl

theorem Small.trap (hb : Small S B D) (hs : Test S) (hx : x ∈ Y)
    (collar : ∀ z ∈ Y, Step (localS S D) x z → z ∈ B) :
    Comp S Y x ⊆ Comp S B x := by
  intro y hxy
  change Reach S Y x y at hxy
  induction hxy with
  | refl => exact Reach.refl (collar x hx ((hs.localS D).refl x))
  | tail p e hy ih => exact Reach.tail ih e (collar _ hy (hb.bridge hs (hs.refl x) ih e))

def remaining (Y : Set X) (W : J → Set X) := Y \ ⋃ j, W j

def attach (L T : Set G) (W V : J → Set X) (j : J) := W j ∪ collar L T (W j) (V j)

theorem remaining_iff {x : X} :
    x ∈ remaining Y W ↔ x ∈ Y ∧ ∀ j, x ∉ W j := by simp [remaining]

theorem remaining_glue (hs : Test S) (ht : Test T) (ha : Small S (remaining A W) D)
    (hb : ∀ j, Small S (tube T (W j)) D)
    (hv : Small (localS S D) (remaining B V) M) :
    Small S (remaining (A ∪ B) (attach (localS S D) T W V)) (enlarged (localS S D) T D M) := by
  let L := localS S D
  let R := remaining (A ∪ B) (attach L T W V)
  intro x
  by_cases hit : ∃ j z, z ∈ V j ∧ Reach S R x z
  · obtain ⟨j, z, hz, p⟩ := hit
    have collar' : ∀ y ∈ R, Step L z y → y ∈ tube T (W j) := by
      intro y hy e
      by_contra outside
      exact (remaining_iff.mp hy).2 j (.inr ⟨⟨z, hz, e⟩, outside⟩)
    refine (((hb j z).sub ((hb j).trap hs p.right collar')).weaken
      (le_max_left D _)).sub ?_
    intro y h
    exact (p.symm hs).trans h
  · have bound := (ha.shortcut hs hv).weaken (enlarged_single (hs.localS D) ht D M)
    refine (bound x).sub (reach_in (remaining A W ∪ remaining B V) x ?_)
    intro y p
    obtain ⟨hy, hn⟩ := remaining_iff.mp p.right
    rcases hy with h|h
    · exact .inl (remaining_iff.mpr ⟨h, fun j h' => hn j (.inl h')⟩)
    · exact .inr (remaining_iff.mpr ⟨h, fun j h' => hit ⟨j, y, h', p⟩⟩)

variable [MeasurableSpace X]

structure Barrier (S T : Set G) (D : ℕ) (Y : Set X) (V : J → Set X) : Prop where
  measurable : ∀ j, MeasurableSet (V j)
  sub : ∀ j, V j ⊆ Y
  cut : ∀ j, Small T (V j) D
  rest : Small S (remaining Y V) D

structure Building (S T : Set G) (D : ℕ) (Y : Set X) (W : J → Set X) : Prop where
  measurable : ∀ j, MeasurableSet (W j)
  cut : ∀ j, Small T (W j) D
  protect : ∀ j, Small S (tube T (W j)) D
  rest : Small S (remaining Y W) D

theorem Building.finish (h : Building S T D Y W) (hY : MeasurableSet Y) :
    Barrier S T D Y (fun j => W j ∩ Y) := by
  refine ⟨fun j => (h.measurable j).inter hY, fun _ => inter_subset_right,
    fun j => (h.cut j).sub (Subset.refl _) inter_subset_left, ?_⟩
  apply h.rest.sub (Subset.refl _)
  intro x hx
  obtain ⟨hy, hj⟩ := remaining_iff.mp hx
  exact remaining_iff.mpr ⟨hy, fun j h => hj j ⟨h, hy⟩⟩

theorem Building.start (S T : Set G) : Building S T 1 (∅ : Set X) (fun _ : J => ∅) := by
  refine ⟨fun _ => MeasurableSet.empty, fun _ => small_empty _ _, ?_, ?_⟩
  · intro j
    refine (small_empty S 1).sub (Subset.refl _) ?_
    rintro y ⟨x, hx, _⟩
    exact False.elim hx
  · exact (small_empty S 1).sub (Subset.refl _) sdiff_subset

theorem Building.next [Countable G] (h : Building S T D A W) (ha : BorelAction G X)
    (hs : Test S) (ht : Test T)
    (hb : Barrier (localS S D) (localT (localS S D) T) M B V) :
    Building S T (enlarged (localS S D) T D M) (A ∪ B) (attach (localS S D) T W V) :=
  ⟨fun j => (h.measurable j).union
      ((ha.tube _ (hb.measurable j)).diff (ha.tube _ (h.measurable j))),
    fun j => (h.cut j).collar_bound (hs.localS D) ht (hb.cut j),
    fun j => (h.protect j).tube_collar hs ht (hb.cut j),
    remaining_glue hs ht h.rest h.protect hb.rest⟩

def plan (S T : Set G) (M : ℕ → ℕ) : ℕ → ℕ
  | 0 => 1
  | i+1 => enlarged (localS S (plan S T M i)) T (plan S T M i) (M i)

def pieces (Y : ℕ → Set X) (n : ℕ) := ⋃ i < n, Y i

theorem barrier_glue [Countable G] (ha : BorelAction G X) (hs : Test S) (ht : Test T)
    (Y : ℕ → Set X) (hY : ∀ i, MeasurableSet (Y i))
    (M : ℕ → ℕ) (n : ℕ)
    (localBarriers : ∀ i < n, ∃ V : J → Set X,
      Barrier (localS S (plan S T M i)) (localT (localS S (plan S T M i)) T) (M i) (Y i) V) :
    ∃ W : J → Set X, Barrier S T (plan S T M n) (pieces Y n) W := by
  have build : ∃ W : J → Set X, Building S T (plan S T M n) (pieces Y n) W := by
    induction n with
    | zero =>
      have e : pieces Y 0 = ∅ := by simp [pieces]
      rw [e, plan]
      exact ⟨_, Building.start _ _⟩
    | succ n ih =>
      obtain ⟨W, hW⟩ := ih (fun i hi => localBarriers i (by omega))
      obtain ⟨V, hV⟩ := localBarriers n (Nat.lt_succ_self _)
      have e : pieces Y (n+1) = pieces Y n ∪ Y n := by
        ext x
        simp only [pieces, mem_iUnion, mem_union]
        constructor
        · rintro ⟨i, hi, hx⟩
          rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with h|rfl
          · exact .inl ⟨i,h,hx⟩
          · exact .inr hx
        · rintro (⟨i, hi, hx⟩|hx)
          · exact ⟨i, by omega, hx⟩
          · exact ⟨n, Nat.lt_succ_self _, hx⟩
      rw [e, plan]
      exact ⟨_, hW.next ha hs ht hV⟩
  obtain ⟨W, hW⟩ := build
  exact ⟨_, hW.finish (MeasurableSet.iUnion fun i =>
    MeasurableSet.iUnion fun _ => hY i)⟩

end Weiss
end
end

/-! ## Paths -/

@[expose] public section
noncomputable section
namespace Weiss

open Classical Set

open scoped Pointwise

variable {G X : Type*} [Group G] [MulAction G X]
variable {S T U L : Set G} {A B Y : Set X} {x y z : X} {D M : ℕ}

def Trail (S : Set G) (Y : Set X) : ℕ → X → X → Prop
  | 0, x, y => x = y ∧ x ∈ Y
  | n+1, x, y => ∃ g ∈ S, Trail S Y n x (g⁻¹ • y) ∧ y ∈ Y

theorem trail_iff : Reach S Y x y ↔ ∃ n, Trail S Y n x y := by
  constructor
  · intro h
    induction h with
    | refl hx => exact ⟨0, rfl, hx⟩
    | tail p e hz ih =>
      obtain ⟨n, hn⟩ := ih
      obtain ⟨g, hg, rfl⟩ := e
      exact ⟨n+1, g, hg, by rwa [inv_smul_smul], hz⟩
  · rintro ⟨n, hn⟩
    induction n generalizing y with
    | zero =>
      obtain ⟨rfl, hx⟩ := hn
      exact .refl hx
    | succ n ih =>
      obtain ⟨g, hg, h, hy⟩ := hn
      exact (ih h).tail ⟨g, hg, smul_inv_smul _ _⟩ hy

def Separated (S : Set G) (C : X → X → Prop) : Prop :=
  ∀ {x y}, C x x → C y y → Step S x y → C x y

def Visible (S : Set G) (C : X → X → Prop) : Prop :=
  ∀ {x y}, C x y → Step S x y

theorem reach_separated : Separated S (Reach S Y) :=
  fun hx hy e => Reach.tail hx e hy.right

theorem Small.visible (h : Small S Y D) (hs : Test S) : Visible (S ^ D) (Reach S Y) :=
  fun p => h.step hs p

theorem Reach.eq_dom : Reach S Y x x ↔ x ∈ Y := ⟨Reach.left, Reach.refl⟩

variable [MeasurableSpace X] [Countable G] [StandardBorelSpace X]

theorem BorelAction.step (ha : BorelAction G X) (S : Set G) :
    BorelRel (Step S : X → X → Prop) :=
  borel_ex fun g => (borel_const (g ∈ S)).and
    (borel_equal.pull ((ha g).comp measurable_fst) measurable_snd)

theorem BorelAction.trail (ha : BorelAction G X) (S : Set G) (hY : MeasurableSet Y)
    (n : ℕ) : BorelRel (Trail S Y n) := by
  have bp : Borel (fun x => x ∈ Y) := hY
  induction n with
  | zero => exact Borel.and borel_equal (bp.comp measurable_fst)
  | succ n ih =>
    exact borel_ex fun g => (borel_const (g ∈ S)).and
      ((ih.pull measurable_fst ((ha g⁻¹).comp measurable_snd)).and (bp.comp measurable_snd))

theorem BorelAction.reach (ha : BorelAction G X) (S : Set G) (hY : MeasurableSet Y) :
    BorelRel (Reach S Y) :=
  (borel_ex (ha.trail S hY)).congr fun _ => trail_iff.symm

theorem Small.cells (h : Small S Y D) (ha : BorelAction G X) (hs : Test S)
    (hY : MeasurableSet Y) : Cells (Orbit G) (Reach S Y) :=
  ⟨fun p => p.symm hs, Reach.trans, ha.reach S hY, fun x => (h x).1, Reach.orbit⟩

omit [StandardBorelSpace X] in
theorem BorelAction.ex_orbit {Z : Type*} [MeasurableSpace Z] (ha : BorelAction G X)
    {p : Z → X → Prop} {f : Z → X} (hf : Measurable f)
    (h : Borel (fun w : Z × X => p w.1 w.2))
    (mem : ∀ z x, p z x → Orbit G (f z) x) : Borel (fun z => ∃ x, p z x) := by
  have bg : ∀ g : G, Borel (fun z => p z (g • f z)) :=
    fun g => h.comp (measurable_id.prodMk ((ha g).comp hf))
  refine (borel_ex bg).congr ?_
  intro z
  constructor
  · rintro ⟨g, hg⟩
    exact ⟨g • f z, hg⟩
  · rintro ⟨x, hx⟩
    obtain ⟨g, rfl⟩ := mem z x hx
    exact ⟨g, hx⟩

end Weiss
end
end

/-! ## Inflate -/

@[expose] public section
noncomputable section
namespace Weiss

open Classical Set

open scoped Pointwise

variable {G X : Type*} [Group G] [MulAction G X]
variable {S T U L : Set G} {A B Y : Set X} {x y z : X} {D M : ℕ}

variable {P C R : X → X → Prop} {F I : Set G}

theorem Test.unit (G : Type*) [Group G] : Test (1 : Set G) :=
  ⟨finite_singleton _, mem_one.mpr rfl,
    fun h => mem_one.mpr (by rw [mem_one.mp h, inv_one])⟩

theorem Test.union (h : Test S) (k : Test T) : Test (S ∪ T) :=
  ⟨h.fin.union k.fin, .inl h.one, by
    rintro _ (hg|hg)
    · exact .inl (h.inv hg)
    · exact .inr (k.inv hg)⟩

theorem Visible.fin (h : Visible S C) (hs : S.Finite) (x : X) :
    {y | C x y}.Finite := by
  refine (hs.image (fun g : G => g • x)).subset ?_
  intro y hy
  obtain ⟨g, hg, he⟩ := h hy
  exact ⟨g, hg, he⟩

theorem Visible.mono (h : Visible S C) (htu : S ⊆ T) : Visible T C :=
  fun h' => (h h').mono htu

def radius (F I : Set G) (n : ℕ) := (F ∪ I) ^ (2*n + 1)
def separation (F I : Set G) (n : ℕ) := radius F I n * radius F I n
def witness (F I U : Set G) (n : ℕ) := radius F I n * U * radius F I n

theorem radius_test (hF : Test F) (hI : Test I) (n : ℕ) : Test (radius F I n) :=
  (hF.union hI).pow _

theorem separation_test (hF : Test F) (hI : Test I) (n : ℕ) :
    Test (separation F I n) := by
  have h := radius_test hF hI n
  simpa only [separation, mul_one] using h.sandwich (Test.unit G)

theorem witness_test (hF : Test F) (hI : Test I) (hU : Test U) (n : ℕ) :
    Test (witness F I U n) := (radius_test hF hI _).sandwich hU

/-- A chain of i jump steps, with saturation by P at both ends and between jumps. -/
def spanAt (P : X → X → Prop) (I : Set G) : ℕ → X → X → Prop
  | 0, x, y => P x y
  | i+1, x, y => ∃ a b, P x a ∧ Step I a b ∧ spanAt P I i b y

def grow (R C : X → X → Prop) (x y : X) : Prop :=
  ∃ a b, R x a ∧ R y b ∧ C a b

def row (P : X → X → Prop) (I : Set G) (i : ℕ) (C : X → X → Prop) :=
  grow (spanAt P I i) C

variable [MeasurableSpace X]

structure Guard (F : Set G) (P : X → X → Prop) : Prop extends Cells (Orbit G) P where
  refl : ∀ x, P x x
  visible : Visible F P

theorem Guard.eq [StandardBorelSpace X] (hF : Test F) : Guard F (Eq : X → X → Prop) :=
  ⟨⟨Eq.symm, Eq.trans, borel_equal, fun x => (finite_singleton x).subset
    (fun _ h => Eq.symm h), by rintro x _ rfl; exact (orbit_equiv _ _).refl x⟩,
    fun _ => rfl, by rintro x _ rfl; exact hF.refl x⟩

theorem Guard.span_visible (hp : Guard F P) (hF : Test F) (hI : Test I) {i n : ℕ}
    (hi : i ≤ n) : Visible (radius F I n) (spanAt P I i) := by
  have vis (k : ℕ) : Visible (radius F I k) (spanAt P I k) := by
    induction k with
    | zero =>
      intro x y p
      rw [radius, Nat.mul_zero, zero_add, pow_one]
      exact (hp.visible p).mono subset_union_left
    | succ k ih =>
      rintro x y ⟨a,b,px,e,r⟩
      unfold radius
      rw [show 2 * (k+1) + 1 = 2*k + 1 + 1 + 1 by omega, pow_succ, pow_succ]
      exact ((ih r).comp (e.mono subset_union_right)).comp ((hp.visible px).mono subset_union_left)
  intro x y p
  exact (vis i p).mono (pow_subset_pow_right (hF.union hI).one (show 2*i+1 ≤ 2*n+1 by omega))

theorem Guard.span_left (hp : Guard F P) (i : ℕ) (p : P x y)
    (r : spanAt P I i y z) : spanAt P I i x z := by
  cases i with
  | zero => exact hp.trans p r
  | succ i =>
    obtain ⟨a,b,h,e,s⟩ := r
    exact ⟨a,b,hp.trans p h,e,s⟩

theorem Guard.span_refl (hp : Guard F P) (hI : Test I) (i : ℕ) (x : X) :
    spanAt P I i x x := by
  induction i with
  | zero => exact hp.refl x
  | succ i ih => exact ⟨x,x,hp.refl x,hI.refl x,ih⟩

theorem Guard.grow_left (hp : Guard F P) {i : ℕ} (p : P x y)
    (c : row P I i C y z) : row P I i C x z := by
  obtain ⟨a,b,r,s,h⟩ := c
  exact ⟨a,b,hp.span_left i p r,s,h⟩

theorem Guard.grow_right (hp : Guard F P) {i : ℕ} (p : P y z)
    (c : row P I i C x y) : row P I i C x z := by
  obtain ⟨a,b,r,s,h⟩ := c
  exact ⟨a,b,r,hp.span_left i (hp.symm p) s,h⟩

theorem Guard.include_seed (hp : Guard F P) (hI : Test I) (i : ℕ) (c : C x y) :
    row P I i C x y :=
  ⟨x,y,hp.span_refl hI i x,hp.span_refl hI i y,c⟩

theorem Guard.grow_step (hp : Guard F P) (hI : Test I) {i j : ℕ} (h : i < j)
    (e : Step I x y) (c : row P I i C x x) : row P I j C x y := by
  change i+1 ≤ j at h
  induction j, h using Nat.le_induction with
  | base =>
    obtain ⟨a,b,r,s,v⟩ := c
    exact ⟨a,b,⟨x,x,hp.refl x,hI.refl _,r⟩,⟨y,x,hp.refl y,e.symm hI,s⟩,v⟩
  | succ j _ ih =>
    obtain ⟨a,b,r,s,v⟩ := ih
    exact ⟨a,b,⟨x,x,hp.refl x,hI.refl _,r⟩,⟨y,y,hp.refl y,hI.refl _,s⟩,v⟩

omit [MeasurableSpace X] in
theorem grow_visible (hR : Visible S R) (hs : Test S) (hc : Visible U C) :
    Visible (S * U * S) (grow R C) := by
  rintro x y ⟨a,b,r,s,c⟩
  exact (((hR s).symm hs).comp (hc c)).comp (hR r)

theorem Guard.row_visible (hp : Guard F P) (hF : Test F) (hI : Test I)
    (hc : Visible U C) {i n : ℕ} (hi : i ≤ n) :
    Visible (witness F I U n) (row P I i C) :=
  grow_visible (hp.span_visible hF hI hi) (radius_test hF hI _) hc

variable [Countable G]

theorem Guard.span_borel (hp : Guard F P) (ha : BorelAction G X) (I : Set G) (i : ℕ) :
    BorelRel (spanAt P I i) := by
  induction i with
  | zero => exact hp.borel
  | succ i ih =>
    have b (g t : G) : Borel (fun z : X × X =>
        P z.1 (g • z.1) ∧ t ∈ I ∧ spanAt P I i (t • g • z.1) z.2) :=
      (hp.borel.pull measurable_fst ((ha g).comp measurable_fst)).and
        ((borel_const (t ∈ I)).and (ih.pull
          ((ha t).comp ((ha g).comp measurable_fst)) measurable_snd))
    refine (borel_ex fun g => borel_ex (b g)).congr ?_
    rintro ⟨x,y⟩
    constructor
    · rintro ⟨g,t,p,ht,r⟩
      exact ⟨g • x,t • g • x,p,⟨t,ht,rfl⟩,r⟩
    · rintro ⟨a,b,p,⟨t,ht,rfl⟩,r⟩
      obtain ⟨g,rfl⟩ := hp.inside p
      exact ⟨g,t,p,ht,r⟩

theorem grow_borel (ha : BorelAction G X) (hr : BorelRel R) (hv : Visible S R)
    (hc : BorelRel C) : BorelRel (grow R C) := by
  have b (g t : G) : Borel (fun z : X × X =>
      R z.1 (g • z.1) ∧ R z.2 (t • z.2) ∧ C (g • z.1) (t • z.2)) :=
    (hr.pull measurable_fst ((ha g).comp measurable_fst)).and
      ((hr.pull measurable_snd ((ha t).comp measurable_snd)).and
        (hc.pull ((ha g).comp measurable_fst) ((ha t).comp measurable_snd)))
  refine (borel_ex fun g => borel_ex (b g)).congr ?_
  rintro ⟨x,y⟩
  constructor
  · rintro ⟨g,t,p,q,c⟩
    exact ⟨_,_,p,q,c⟩
  · rintro ⟨a,b,p,q,c⟩
    obtain ⟨g,rfl⟩ := (hv p).orbit
    obtain ⟨t,rfl⟩ := (hv q).orbit
    exact ⟨g,t,p,q,c⟩

theorem Guard.row_cells (hp : Guard F P) (ha : BorelAction G X)
    (hF : Test F) (hI : Test I) (hU : Test U)
    (hc : Cells (Orbit G) C) (hv : Visible U C) {i n : ℕ}
    (hi : i ≤ n) (sep : Separated (separation F I n) C) :
    Cells (Orbit G) (row P I i C) := by
  have vis : Visible (radius F I n) (spanAt P I i) := hp.span_visible hF hI hi
  have fin : Visible (witness F I U n) (row P I i C) := hp.row_visible hF hI hv hi
  refine ⟨?_, ?_, grow_borel ha (hp.span_borel ha I i) vis hc.borel,
    Visible.fin fin (witness_test hF hI hU _).fin, fun h => (fin h).orbit⟩
  · rintro x y ⟨a,b,p,q,c⟩
    exact ⟨b,a,q,p,hc.symm c⟩
  · rintro x y z ⟨a,b,p,q,c⟩ ⟨u,v,r,s,d⟩
    have step := (vis r).comp ((vis q).symm (radius_test hF hI n))
    have bu := sep (hc.right c) (hc.left d) step
    exact ⟨a,v,p,s,hc.trans c (hc.trans bu d)⟩

end Weiss
end
end

/-! ## Rows -/

@[expose] public section
noncomputable section
namespace Weiss

open Classical Set

open scoped Pointwise

variable {G X : Type*} [Group G] [MulAction G X]
variable {S T U L : Set G} {A B Y : Set X} {x y z : X} {D M : ℕ}

variable {P C : X → X → Prop} {F I : Set G} [MeasurableSpace X]

def collect (P : X → X → Prop) (I : Set G) (C : X → X → Prop) (x y : X) :=
  P x y ∨ row P I 1 C x y

theorem Guard.same (hp : Guard F P) {i : ℕ} (hc : Cells (Orbit G) (row P I i C))
    (p : P x y) : Same (row P I i C) x y := by
  by_cases hx : row P I i C x x
  · exact .inl (hp.grow_right p hx)
  · exact .inr ⟨hx, fun h => hx (hc.left (hp.grow_left p h))⟩

theorem Guard.capture (hp : Guard F P) (hI : Test I)
    (hc : Cells (Orbit G) (row P I 1 C)) (e : Step I x y)
    (divides : ¬ Same (row P I 0 C) x y) :
    collect P I C x y := by
  by_cases hx : row P I 0 C x x
  · exact .inr (hp.grow_step hI (by decide : 0 < 1) e hx)
  · have hy : row P I 0 C y y := by_contra fun h => divides (.inr ⟨hx,h⟩)
    exact .inr (hc.symm (hp.grow_step hI (by decide : 0 < 1) (e.symm hI) hy))

theorem Guard.collect (hp : Guard F P) (hF : Test F) (hI : Test I) (hU : Test U)
    (hc : Cells (Orbit G) (row P I 1 C)) (hv : Visible U C) :
    Guard (witness F I U 1) (Weiss.collect P I C) := by
  have vis : Visible (witness F I U 1) (Weiss.collect P I C) := by
    rintro x y (p|p)
    · have r := radius_test hF hI 1
      have s : Step (radius F I 1) x y :=
        (hp.visible p).mono (Subset.trans subset_union_left ((hF.union hI).inc (by decide : 1 ≤ 2*1+1)))
      exact ((s.comp (hU.refl x)).comp (r.refl x))
    · exact hp.row_visible hF hI hv le_rfl p
  refine ⟨⟨?_, ?_, Borel.or hp.borel hc.borel, Visible.fin vis (witness_test hF hI hU 1).fin,
    fun h => (vis h).orbit⟩, fun x => .inl (hp.refl x), vis⟩
  · rintro x y (p|p)
    · exact .inl (hp.symm p)
    · exact .inr (hc.symm p)
  · rintro x y z (p|p) (q|q)
    · exact .inl (hp.trans p q)
    · exact .inr (hp.grow_left p q)
    · exact .inr (hp.grow_right q p)
    · exact .inr (hc.trans p q)

variable {J : Type*} {R : J → X → X → Prop}

def covered (R : J → X → X → Prop) (x : X) := ∃ j, R j x x

def atom (R : J → X → X → Prop) (x y : X) :=
  x = y ∨ (covered R x ∧ ∀ j, Same (R j) x y)

theorem atom_same (h : ∀ j, Cells (Orbit G) (R j)) (a : atom R x y) :
    ∀ j, Same (R j) x y := by
  rcases a with rfl|h'
  · exact fun j => (h j).same_equiv.refl _
  · exact h'.2

theorem same_covered (h : ∀ j, Cells (Orbit G) (R j)) (a : ∀ j, Same (R j) x y)
    (hx : covered R x) : covered R y := by
  obtain ⟨j,hj⟩ := hx
  exact ⟨j, (h j).right ((a j).resolve_right fun b => b.1 hj)⟩

theorem atom_guard [Countable J] [StandardBorelSpace X] (hS : Test S)
    (h : ∀ j, Cells (Orbit G) (R j)) (v : ∀ j, Visible S (R j)) :
    Guard S (atom R) := by
  have vis : Visible S (atom R) := by
    rintro x y (rfl|⟨⟨j,hj⟩,a⟩)
    · exact hS.refl _
    · exact v j ((a j).resolve_right fun b => b.1 hj)
  refine ⟨⟨?_, ?_, ?_, Visible.fin vis hS.fin, fun h => (vis h).orbit⟩,
    fun _ => .inl rfl, vis⟩
  · rintro x y (rfl|⟨hx,a⟩)
    · exact .inl rfl
    · exact .inr ⟨same_covered h a hx, fun j => (h j).same_equiv.symm (a j)⟩
  · rintro x y z (rfl|⟨hx,a⟩) b
    · exact b
    · exact .inr ⟨hx, fun j => (h j).same_equiv.trans (a j) (atom_same h b j)⟩
  · have hb : Borel (covered R) := borel_ex fun j => (h j).domain
    exact Borel.or borel_equal ((hb.comp measurable_fst).and
      (borel_all fun j => (h j).same_borel))

end Weiss
end
end

/-! ## Budget -/

@[expose] public section
noncomputable section
namespace Weiss

open Classical Set

open scoped Pointwise

variable {G X : Type*} [Group G] [MulAction G X]
variable {S T U L : Set G} {A B Y : Set X} {x y z : X} {D M : ℕ}

variable {J : Type*} {F I : Set G} {P C : J → X → X → Prop}

def distance (P : J → X → X → Prop) (x y : X) : ℕ := {j | ¬P j x y}.ncard

def stage (P : J → X → X → Prop) (I : Set G) (C : J → X → X → Prop) (i : ℕ) :=
  atom (fun j => row (P j) I i (C j))

variable [MeasurableSpace X]

theorem row_unique {R Q : X → X → Prop} (hp : Guard F R) (hI : Test I)
    {i k : ℕ} (hik : i < k)
    (hc : Cells (Orbit G) (row R I k Q)) (e : Step I x y)
    (d : ¬ Same (row R I i Q) x y) : Same (row R I k Q) x y := by
  by_cases hx : row R I i Q x x
  · exact .inl (hp.grow_step hI hik e hx)
  · have hy : row R I i Q y y := by_contra fun h => d (.inr ⟨hx,h⟩)
    exact .inl (hc.symm (hp.grow_step hI hik (e.symm hI) hy))

/-- A failed row injects into the set of failed input columns. This tracks
all columns at once and makes no uniform bound on their number. -/
theorem rows_inject [Finite J] (hp : ∀ j, Guard F (P j)) (hI : Test I)
    (hc : ∀ i ≤ M, ∀ j, Cells (Orbit G) (row (P j) I i (C j)))
    (e : Step I x y) (cov : covered C x)
    (s : Set ℕ) (sub : ∀ i ∈ s, i ≤ M ∧ ¬stage P I C i x y) :
    s.ncard ≤ distance P x y := by
  obtain ⟨j0,hj0⟩ := cov
  let _ : Nonempty J := ⟨j0⟩
  have bad (i : ℕ) (hi : i ∈ s) : ∃ j, ¬ Same (row (P j) I i (C j)) x y := by
    by_contra! h
    exact (sub i hi).2 (.inr ⟨⟨j0,(hp j0).include_seed hI i hj0⟩,h⟩)
  choose! f hf using bad
  refine ncard_le_ncard_of_injOn f ?_ ?_ (toFinite _)
  · intro i hi p
    exact hf i hi ((hp (f i)).same (hc i (sub i hi).1 _) p)
  · have neq (i k : ℕ) (hi : i ∈ s) (hk : k ∈ s) (hik : i < k) : f i ≠ f k := by
      intro eq
      have a := hf i hi
      rw [eq] at a
      exact hf k hk (row_unique (hp (f k)) hI hik (hc k (sub k hk).1 _) e a)
    intro i hi k hk h
    exact le_antisymm (le_of_not_gt fun hki => neq k i hk hi hki h.symm)
      (le_of_not_gt fun hik => neq i k hi hk hik h)

/-- Reserve the last row for output and use all preceding rows as guards
for the next trial. A failed output strictly spends the distance budget. -/
theorem rows_drop [Finite J] (hp : ∀ j, Guard F (P j)) (hI : Test I)
    (hc : ∀ i ≤ M, ∀ j, Cells (Orbit G) (row (P j) I i (C j)))
    (e : Step I x y) (cov : covered C x) :
    let d := distance (fun i : Fin M => stage P I C i.val) x y
    d ≤ distance P x y ∧ (¬ stage P I C M x y → d < distance P x y) := by
  let A := {i : Fin M | ¬ stage P I C i.val x y}
  let B := Fin.val '' A
  have cb : B.ncard = A.ncard := ncard_image_of_injective A Fin.val_injective
  have sub (i) (hi : i ∈ B) : i ≤ M ∧ ¬ stage P I C i x y := by
    obtain ⟨j,hj,rfl⟩ := hi
    exact ⟨j.isLt.le, hj⟩
  have hne : M ∉ B := by
    rintro ⟨j, _, he⟩
    exact j.isLt.ne he
  change A.ncard ≤ distance P x y ∧ (¬ stage P I C M x y → A.ncard < distance P x y)
  rw [← cb]
  refine ⟨rows_inject hp hI hc e cov B sub, ?_⟩
  intro h
  change B.ncard + 1 ≤ _
  rw [← ncard_insert_of_notMem hne ((toFinite A).image _)]
  exact rows_inject hp hI hc e cov (insert M B) (by
    rintro i (rfl|hi)
    · exact ⟨le_rfl,h⟩
    · exact sub _ hi)

theorem stage_guard [Countable G] [StandardBorelSpace X] [Countable J]
    (ha : BorelAction G X) (hF : Test F) (hI : Test I) (hU : Test U)
    (hp : ∀ j, Guard F (P j)) (hc : ∀ j, Cells (Orbit G) (C j))
    (hv : ∀ j, Visible U (C j))
    (sep : ∀ j, Separated (separation F I M) (C j)) {i : ℕ} (hi : i ≤ M) :
    Guard (witness F I U M) (stage P I C i) :=
  atom_guard (witness_test hF hI hU M)
    (fun j => (hp j).row_cells ha hF hI hU (hc j) (hv j) hi (sep j))
    (fun j => (hp j).row_visible hF hI (hv j) hi)

end Weiss
end
end

/-! ## Ledger -/

@[expose] public section
noncomputable section
namespace Weiss

open Classical Set

open scoped Pointwise

variable {G X : Type*} [Group G] [MulAction G X]
variable {S T U L : Set G} {A B Y : Set X} {x y z : X} {D M : ℕ}

variable [MeasurableSpace X] {J : Type*} {E C : X → X → Prop}

def trim (A : Set X) (C : X → X → Prop) (x y : X) : Prop :=
  x ∈ A ∧ y ∈ A ∧ C x y

theorem Cells.trim (hc : Cells E C) (h : MeasurableSet A) : Cells E (Weiss.trim A C) := by
  have b : Borel (fun x => x ∈ A) := h
  exact ⟨fun p => ⟨p.2.1,p.1,hc.symm p.2.2⟩,
    fun p q => ⟨p.1,q.2.1,hc.trans p.2.2 q.2.2⟩,
    (b.comp measurable_fst).and ((b.comp measurable_snd).and hc.borel),
    fun x => (hc.finite x).subset fun _ h => h.2.2, fun h => hc.inside h.2.2⟩

def Often (C : ℕ → J → X → X → Prop) : Set X :=
  {x | ∀ m, ∃ n ≥ m, covered (C n) x}

theorem often_borel [Countable J] {C : ℕ → J → X → X → Prop}
    (h : ∀ n j, Cells E (C n j)) : MeasurableSet (Often C) :=
  borel_all fun m => borel_ex fun n =>
    (borel_const (m ≤ n)).and (borel_ex fun j => (h n j).domain)

omit [MeasurableSpace X] in
theorem not_often {C : ℕ → J → X → X → Prop} (h : x ∉ Often C) :
    ∃ k, ∀ n ≥ k, ¬covered (C n) x := by
  by_contra! hh
  exact h hh

omit [MeasurableSpace X] in
theorem least_tail (f : ℕ → ℕ) (p : ℕ → Prop)
    (N : ℕ) (h : ∀ n ≥ N, f (n+1) ≤ f n ∧ (¬p n → f (n+1) < f n)) :
    ∃ m, ∀ n ≥ m, p n := by
  have ex : ∃ v, ∃ m ≥ N, f m = v := ⟨f N, N, le_rfl, rfl⟩
  obtain ⟨m, hm, hfm⟩ := Nat.find_spec ex
  refine ⟨m, fun n hn => ?_⟩
  have hfn : f n ≤ f m := by
    induction hn with
    | refl => exact le_rfl
    | step hmn ih => exact (h _ (hm.trans hmn)).1.trans ih
  by_contra bad
  have below := (h n (hm.trans hn)).2 bad
  have lower : Nat.find ex ≤ f (n+1) := Nat.find_min' ex ⟨n+1, by omega, rfl⟩
  rw [← hfm] at lower
  exact (not_lt_of_ge lower) (below.trans_le hfn)

omit [MeasurableSpace X] in
theorem finite_stable [Finite J] {p : ℕ → J → Prop}
    (N : ℕ) (h : ∀ j, ∀ a ≥ N, ∀ b > a, ¬p a j → p b j) :
    ∃ k, ∀ n ≥ k, ∀ j, p n j := by
  have each (j : J) : ∃ m, ∀ n ≥ m, p n j := by
    by_cases bad : ∃ a ≥ N, ¬p a j
    · obtain ⟨a, ha, hab⟩ := bad
      exact ⟨a+1, fun b hb => h j a ha b hb hab⟩
    · exact ⟨N, fun n hn => by_contra fun h => bad ⟨n,hn,h⟩⟩
  choose k hk using each
  obtain ⟨M,hM⟩ := (finite_range k).bddAbove
  exact ⟨M, fun n hn j => hk j n (le_trans (hM (mem_range_self j)) hn)⟩

theorem same_covered_general {R : J → X → X → Prop} (h : ∀ j, Cells E (R j))
    (a : ∀ j, Same (R j) x y) (hx : covered R x) : covered R y := by
  obtain ⟨j,hj⟩ := hx
  exact ⟨j, (h j).right ((a j).resolve_right fun b => b.1 hj)⟩

/-- Primary cells need not cover every point at any fixed trial. Where
they are eventually absent, only the secondary output needs to stabilize. -/
theorem two_scale_codes [Finite J] [StandardBorelSpace X] (hY : MeasurableSet Y)
    (C : ℕ → J → X → X → Prop) (Q : ℕ → X → X → Prop)
    (hc : ∀ n j, Cells E (C n j)) (hq : ∀ n, Cells E (Q n))
    (refl : ∀ n x, Q n x x)
    (primary : ∀ x ∈ Y, ∀ y ∈ Y, E x y → ∃ m, ∀ n ≥ m, ∀ j, Same (C n j) x y)
    (secondary : ∀ x ∈ Y, ∀ y ∈ Y, E x y → x ∉ Often C → ∃ m, ∀ n ≥ m, Q n x y) :
    HyperfiniteOn E Y := by
  let A := Often C
  have b : MeasurableSet A := often_borel hc
  let R (n : ℕ) : Option J → X → X → Prop
    | none => trim Aᶜ (Q n)
    | some j => trim A (C n j)
  have hr : ∀ n i, Cells E (R n i) := by
    rintro n (_|j)
    · exact (hq n).trim b.compl
    · exact (hc n j).trim b
  refine hyperfinite_from_cells hY R hr ?_ ?_
  · intro x _ m
    by_cases hx : x ∈ A
    · obtain ⟨n,hn,j,hj⟩ := hx m
      exact ⟨n,hn,some j,hx,hx,hj⟩
    · exact ⟨m,le_rfl,none,hx,hx,refl m x⟩
  · intro x hx y hy hxy
    obtain ⟨m,hm⟩ := primary x hx y hy hxy
    by_cases ax : x ∈ A
    · have ay : y ∈ A := by
        intro k
        obtain ⟨n,hn,hn'⟩ := ax (max m k)
        exact ⟨n,(le_max_right _ _).trans hn,
          same_covered_general (hc n) (hm n ((le_max_left _ _).trans hn)) hn'⟩
      refine ⟨m, fun n hn => ?_⟩
      rintro (_|j)
      · exact .inr ⟨fun h => h.1 ax, fun h => h.1 ay⟩
      · rcases hm n hn j with h|⟨h,h'⟩
        · exact .inl ⟨ax,ay,h⟩
        · exact .inr ⟨fun a => h a.2.2, fun a => h' a.2.2⟩
    · have ay : y ∉ A := by
        intro ay
        apply ax
        intro k
        obtain ⟨n,hn,hn'⟩ := ay (max m k)
        exact ⟨n,(le_max_right _ _).trans hn,
          same_covered_general (hc n) (fun j => (hc n j).same_equiv.symm
            (hm n ((le_max_left _ _).trans hn) j)) hn'⟩
      obtain ⟨k,hk⟩ := secondary x hx y hy hxy ax
      refine ⟨k, fun n hn => ?_⟩
      rintro (_|j)
      · exact .inl ⟨ax,ay,hk n hn⟩
      · exact .inr ⟨fun h => ax h.1, fun h => ay h.1⟩

end Weiss
end
end

/-! ## Advance -/

@[expose] public section
noncomputable section
namespace Weiss

open Classical Set

open scoped Pointwise

variable {G X : Type*} [Group G] [MulAction G X]
variable {S T U L : Set G} {A B Y : Set X} {x y z : X} {D M : ℕ}

variable {J : Type*} {F I : Set G} [MeasurableSpace X]

/-- At scale S, use J separated families with a single test of witness
labels. The missing points lie in q sets with bounded T-components. -/
def TwoCover (J : Type*) (Y : Set X) (S T U : Set G) (q : ℕ) : Prop :=
  ∃ C : J → X → X → Prop, (∀ j, Cells (Orbit G) (C j) ∧
      Visible U (C j) ∧ Separated S (C j)) ∧
    ∃ W : Fin q → Set X, ∃ d : ℕ,
      (∀ i, MeasurableSet (W i) ∧ Small T (W i) d) ∧
      ∀ x ∈ Y, covered C x ∨ ∃ i, x ∈ W i

/-- All predictions are made before seeing the ambient test. -/
def Plans (J : Type*) (Y : Set X) (I A B : Set G) (q : ℕ) : Prop :=
  ∀ F, Test F → F ⊆ A → ∀ T, Test T →
    ∃ U, Test U ∧ witness F I U 1 ⊆ B ∧ TwoCover J Y (separation F I 1) T U q

structure Guards (J : Type*) (G X : Type*) [Group G] [MulAction G X]
    [MeasurableSpace X] where
  labels : Set G
  test : Test labels
  rel : J → X → X → Prop
  valid : ∀ j, Guard labels (rel j)

structure State (J : Type*) (X : Type*) [MulAction G X] [MeasurableSpace X]
    (A : Set G) (q : ℕ) where
  root : Guards J G X
  cap : root.labels ⊆ A
  cuts : Guards (Fin q) G X

def Guards.start (J : Type*) (G X : Type*) [Group G] [MulAction G X]
    [MeasurableSpace X] [StandardBorelSpace X] : Guards J G X :=
  ⟨1, Test.unit G, fun _ => Eq, fun _ => Guard.eq (Test.unit G)⟩

def State.start [StandardBorelSpace X] (J : Type*) (q : ℕ) : State J X (1 : Set G) q :=
  ⟨Guards.start _ _ _, Subset.refl _, Guards.start _ _ _⟩

variable {q m : ℕ} {A₀ A₁ : Set G}

structure Advance (Y : Set X) (I : Set G) (s : State J X A₀ q) (t : State J X A₁ m)
    (C : J → X → X → Prop) (Q : X → X → Prop) : Prop where
  cells : ∀ j, Cells (Orbit G) (C j)
  output : Cells (Orbit G) Q
  refl : ∀ x, Q x x
  keep : ∀ j x y, s.root.rel j x y → Same (C j) x y ∧ t.root.rel j x y
  hit : ∀ j x y, Step I x y → ¬Same (C j) x y → t.root.rel j x y
  drop : ∀ x ∈ Y, ∀ y, Step I x y → ¬ covered C x →
    distance t.cuts.rel x y ≤ distance s.cuts.rel x y ∧
      (¬ Q x y → distance t.cuts.rel x y < distance s.cuts.rel x y)

variable [Countable G] [StandardBorelSpace X]

theorem Plans.advance (ha : BorelAction G X) (hI : Test I)
    (h : Plans J Y I A₀ A₁ q) (s : State J X A₀ q) (m : ℕ) :
    ∃ t : State J X A₁ m, ∃ C Q, Advance Y I s t C Q := by
  let B := s.cuts.labels
  let F := s.root.labels
  have hB : Test B := s.cuts.test
  have hF : Test F := s.root.test
  let T := separation B I m
  have hT : Test T := separation_test hB hI m
  obtain ⟨U,hU,cap,C,hc,W,d,hw,cov⟩ := h F hF s.cap T hT
  let A (i : Fin q) := Reach T (W i)
  have hA (i : Fin q) : Cells (Orbit G) (A i) :=
    (hw i).2.cells ha hT (hw i).1
  have hAv (i : Fin q) : Visible (T ^ d) (A i) := (hw i).2.visible hT
  have hAs (i : Fin q) : Separated T (A i) := reach_separated
  have hr (i : ℕ) (hi : i ≤ m) :
      Guard (witness B I (T ^ d) m) (stage s.cuts.rel I A i) :=
    stage_guard ha hB hI (hT.pow d) s.cuts.valid hA hAv hAs hi
  let cuts : Guards (Fin m) G X :=
    ⟨_, witness_test hB hI (hT.pow d) m, fun i => stage s.cuts.rel I A i.val,
      fun i => hr i.val i.isLt.le⟩
  let U₀ (j : J) := row (s.root.rel j) I 0 (C j)
  let Q := stage s.cuts.rel I A m
  have hh (j : J) (i : ℕ) (hi : i ≤ 1) : Cells (Orbit G) (row (s.root.rel j) I i (C j)) :=
    (s.root.valid j).row_cells ha hF hI hU (hc j).1 (hc j).2.1 hi (hc j).2.2
  let primary : Guards J G X :=
    ⟨_, witness_test hF hI hU 1, fun j => collect (s.root.rel j) I (C j),
      fun j => (s.root.valid j).collect hF hI hU (hh j 1 le_rfl) (hc j).2.1⟩
  refine ⟨⟨primary, cap, cuts⟩, U₀, Q, fun j => hh j 0 (by decide),
    (hr m le_rfl).toCells, (hr m le_rfl).refl, ?_, ?_, ?_⟩
  · exact fun j _ _ h => ⟨(s.root.valid j).same (hh j 0 (by decide)) h, .inl h⟩
  · exact fun j _ _ e h => (s.root.valid j).capture hI (hh j 1 le_rfl) e h
  · intro x hx y e miss
    have found : covered A x := by
      rcases cov x hx with ⟨j,hj⟩|⟨i,hi⟩
      · exact (miss ⟨j,(s.root.valid j).include_seed hI 0 hj⟩).elim
      · exact ⟨i,.refl hi⟩
    have cells (i) (hi : i ≤ m) (j : Fin q) :
        Cells (Orbit G) (row (s.cuts.rel j) I i (A j)) :=
      (s.cuts.valid j).row_cells ha hB hI (hT.pow d) (hA j) (hAv j) hi (hAs j)
    exact rows_drop s.cuts.valid hI cells e found

end Weiss
end
end

/-! ## Plan -/

@[expose] public section
noncomputable section
namespace Weiss

open Classical Set

open scoped Pointwise

variable {G X : Type*} [Group G] [MulAction G X]
variable {S T U L : Set G} {A B Y : Set X} {x y z : X} {D M : ℕ}

variable {J : Type*} [MeasurableSpace X] [StandardBorelSpace X] [Finite J]

theorem chain_codes {I A : ℕ → Set G} {q : ℕ → ℕ}
    (s : ∀ n, State J X (A n) (q n)) (C : ℕ → J → X → X → Prop)
    (Q : ℕ → X → X → Prop)
    (h : ∀ n, Advance Y (I n) (s n) (s (n+1)) (C n) (Q n))
    (hY : MeasurableSet Y) (ex : ∀ g : G, ∃ k, ∀ n ≥ k, g ∈ I n) :
    HyperfiniteOn (Orbit G) Y := by
  refine two_scale_codes hY C Q (fun n => (h n).cells) (fun n => (h n).output)
    (fun n => (h n).refl) ?_ ?_
  · rintro x _ y _ ⟨g, rfl⟩
    obtain ⟨k,hk⟩ := ex g
    refine finite_stable (p := fun n j => Same (C n j) x (g • x)) k ?_
    intro j a ha b hb d
    have e : Step (I a) x (g • x) := ⟨g,hk a ha,rfl⟩
    have keep : (s b).root.rel j x (g • x) := by
      change a + 1 ≤ b at hb
      induction b, hb using Nat.le_induction with
      | base => exact (h a).hit _ _ _ e d
      | succ n _ ih => exact ((h n).keep _ _ _ ih).2
    exact ((h b).keep _ _ _ keep).1
  · rintro x hx y _ ⟨g, rfl⟩ hbad
    obtain ⟨k,hk⟩ := ex g
    obtain ⟨l,hl⟩ := not_often hbad
    refine least_tail (fun n => distance (s n).cuts.rel x (g • x))
      (fun n => Q n x (g • x)) (max k l) ?_
    intro n hn
    exact (h n).drop x hx _ ⟨g,hk n ((le_max_left _ _).trans hn),rfl⟩
      (hl n ((le_max_right _ _).trans hn))

theorem planned_hyperfinite [Countable G] (ha : BorelAction G X) (hY : MeasurableSet Y)
    (I A : ℕ → Set G) (q : ℕ → ℕ)
    (hI : ∀ n, Test (I n)) (ex : ∀ g : G, ∃ k, ∀ n ≥ k, g ∈ I n)
    (init : A 0 = 1) (h : ∀ n, Plans J Y (I n) (A n) (A (n+1)) (q n)) :
    HyperfiniteOn (Orbit G) Y := by
  let StateAt (n : ℕ) := State J X (A n) (q n)
  have go (n) (s : StateAt n) : ∃ t : StateAt (n+1), ∃ C Q, Advance Y (I n) s t C Q :=
    (h n).advance ha (hI n) s (q (n+1))
  choose advanceState C Q adv using go
  have start : Nonempty (StateAt 0) := by
    unfold StateAt
    rw [init]
    exact ⟨State.start _ _⟩
  let seq : ∀ n, StateAt n := Nat.rec (motive := StateAt) (Classical.choice start) advanceState
  exact chain_codes seq (fun n => C n (seq n)) (fun n => Q n (seq n))
    (fun n => adv n (seq n)) hY ex

/-- For prediction it suffices to have upward control of finite tests and
closure under finite products and finite unions. -/
structure Caps (G : Type*) [Group G] where
  mem : Set G → Prop
  finite : ∀ {S : Set G}, S.Finite → mem S
  union : ∀ {A B}, mem A → mem B → mem (A ∪ B)
  product : ∀ {A B}, mem A → mem B → mem (A * B)

theorem Caps.pow (b : Caps G) (h : b.mem S) (n : ℕ) : b.mem (S ^ n) := by
  induction n with
  | zero =>
    rw [pow_zero]
    exact b.finite (Test.unit G).fin
  | succ n ih =>
    rw [pow_succ]
    exact b.product ih h

def H (b : Caps G) (J : Type*) (Y : Set X) : Prop :=
  ∀ A, b.mem A → ∃ B q, b.mem B ∧ ∀ S, Test S → S ⊆ A →
    ∀ T, Test T → ∃ U, Test U ∧ U ⊆ B ∧ TwoCover J Y S T U q

omit [StandardBorelSpace X] [Finite J] in
theorem H.step {b : Caps G} (h : H b J Y) (hI : Test S)
    (A : Set G) (ha : b.mem A) : ∃ A' q, b.mem A' ∧ Plans J Y S A A' q := by
  let R := radius A S 1
  have hr : b.mem R := b.pow (b.union ha (b.finite hI.fin)) _
  obtain ⟨B,q,hb,p⟩ := h _ (b.product hr hr)
  refine ⟨R * B * R,q,b.product (b.product hr hb) hr,?_⟩
  intro F hF sub T hT
  have inc : radius F S 1 ⊆ R := pow_subset_pow_left (union_subset_union sub (Subset.refl _))
  obtain ⟨U,hU,hu,c⟩ := p _ (separation_test hF hI 1) (mul_subset_mul inc inc) T hT
  exact ⟨U,hU,mul_subset_mul (mul_subset_mul inc hu) inc,c⟩

theorem tests_exhaust (G : Type*) [Group G] [Countable G] :
    ∃ I : ℕ → Set G, (∀ n, Test (I n)) ∧ (∀ g : G, ∃ k, ∀ n ≥ k, g ∈ I n) := by
  obtain ⟨a,onto⟩ := exists_surjective_nat G
  let S (n : ℕ) := a '' Iic n
  refine ⟨fun n => insert 1 (S n ∪ (S n)⁻¹), ?_, ?_⟩
  · intro n
    have fin : (S n).Finite := (finite_Iic n).image _
    refine ⟨(fin.union fin.inv).insert _, mem_insert _ _, ?_⟩
    rintro g (rfl|h|h)
    · exact .inl inv_one
    · exact .inr (.inr (mem_inv.mpr (by rwa [inv_inv])))
    · exact .inr (.inl (mem_inv.mp h))
  · intro g
    obtain ⟨k,rfl⟩ := onto g
    exact ⟨k,fun n hn => .inr (.inl ⟨k,hn,rfl⟩)⟩

/-- The fixed-level two-scale theorem with no growth restriction on the
secondary palette. All points are covered by the final exhaustion. -/
theorem H.hyperfinite [Countable G] {b : Caps G} (h : H b J Y)
    (ha : BorelAction G X) (hY : MeasurableSet Y) :
    HyperfiniteOn (Orbit G) Y := by
  obtain ⟨I,hI,ex⟩ := tests_exhaust G
  let Cap := {A : Set G // b.mem A}
  have step (n : ℕ) (A : Cap) : ∃ B : Cap, ∃ q, Plans J Y (I n) A.val B.val q := by
    obtain ⟨B,q,hB,hp⟩ := h.step (hI n) A.val A.property
    exact ⟨⟨B,hB⟩,q,hp⟩
  choose advanceState num plan using step
  let A : ℕ → Cap := Nat.rec (motive := fun _ => Cap)
    ⟨1, b.finite (Test.unit G).fin⟩ advanceState
  exact planned_hyperfinite ha hY I (fun n => (A n).val) (fun n => num n (A n))
    hI ex rfl (fun n => plan n (A n))

/-- Countably many domains, even non-invariant and with unrelated palettes,
suffice when the acting group itself is fixed. -/
theorem hyperfinite_of_domain_covers [Countable G] (ha : BorelAction G X)
    (Y : ℕ → Set X) (hb : ∀ i, MeasurableSet (Y i))
    (cover : ∀ x, ∃ i, x ∈ Y i)
    (h : ∀ i, ∃ b : Caps G, ∃ k : ℕ, H b (Fin k) (Y i)) :
    Hyperfinite (MulAction.orbitRel G X).r := by
  rw [← orbit_eq]
  refine hyperfinite_union (orbit_equiv G X) (fun i => Sat G (Y i))
    (fun i => ha.sat (hb i)) (fun _ _ _ p a => sat_inv p a) ?_ ?_
  · intro x
    obtain ⟨i,hi⟩ := cover x
    exact ⟨i,1,by rwa [one_smul]⟩
  · intro i
    obtain ⟨b,k,hk⟩ := h i
    exact hyperfinite_saturation ha (hb i) (hk.hyperfinite ha (hb i))

end Weiss
end
end
