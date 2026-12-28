module

public import LocalCV
public import Horizontal

/-!
Erasing a fixed number of cuts. The finite relations below live on
the original action. A column records a unary domain at each stage
and an increasing finite guard. The next guard absorbs a three-step
neighborhood of every point in that domain.
-/
@[expose] public section
noncomputable section
namespace Weiss.Ordered

open Classical Set
open scoped Pointwise

variable {G X I : Type*} [Group G] [MulAction G X] [MeasurableSpace X]
    {B S : Set G} {A U : Set X} {q k n : ℕ} {E : X → X → Prop} {x y : X}

/-- Paste countably many colorings when the piece code agrees across
the edges which have to be checked. -/
theorem paste [Countable I] [Nonempty I] {P : X → I → Prop}
    (m : ∀ i, Borel fun x => P x i)
    (congr : ∀ x ∈ A, ∀ y ∈ A, E x y → ∀ i, P x i ↔ P y i)
    (ex : ∀ x ∈ A, ∃ i, P x i) (ma : MeasurableSet A)
    (c : ∀ i, Colorable E {x | x ∈ A ∧ P x i} k) :
    Colorable E A k := by
  have a (x) : ∃ i, x ∈ A → P x i := by
    by_cases h : x ∈ A
    · obtain ⟨i,hi⟩ := ex x h
      exact ⟨_,fun _ => hi⟩
    exact ⟨Classical.arbitrary I,fun w => (h w).elim⟩
  obtain ⟨d,md,h,eq⟩ := chooseCode (P := fun x i => x ∈ A → P x i)
    (fun i => Borel.imp ma (m i)) a
  choose f mf good using c
  have u : Fibers fun x => f (d x) x := fun j =>
    (borel_ex fun i => (md i).and (mf i j)).congr fun _ => by simp
  refine ⟨_,u,?_⟩
  intro x hx y hy e
  have t := eq x y (fun i => by simp only [hx,hy,congr x hx y hy e i,true_implies])
  exact fun z => good _ x ⟨hx,h _ hx⟩ y ⟨hy,t.symm ▸ h _ hy⟩ e
    (z.trans (congrArg (fun i => f i y) t.symm))

def OnGuards (G : Type*) [Group G] [MulAction G X] (E : X → X → Prop) (A : Set X)
    (k : ℕ) :=
  ∀ (S : Set G) (R : X → X → Prop), Test S → Guard S R →
    Colorable (fun x y => E x y ∧ R x y) A k

def After (E : X → X → Prop) (A : Set X) (T : Set G) (q k : ℕ) :=
  ∃ Z : Set X, Good T q Z ∧ Colorable E (A ∩ Z) k

namespace Erase

structure StepData (B : Set G) (p r : Guards (Fin q) G X)
    (C : Fin q → Set X) : Prop where
  borel : ∀ i, MeasurableSet (C i)
  keep : ∀ i x y, p.rel i x y → (x ∈ C i ↔ y ∈ C i) ∧ r.rel i x y
  absorb : ∀ i x, x ∈ C i → ∀ y, Step (B^3) x y → r.rel i x y

structure Data (B : Set G) (E : X → X → Prop) (A : Set X) (q k : ℕ) where
  guards : ℕ → Guards (Fin q) G X
  cells : ℕ → Fin q → Set X
  valid : ∀ n, StepData B (guards n) (guards (n+1)) (cells n)
  good : ℕ → Set X
  meas : ∀ n, MeasurableSet (good n)
  color : ∀ n, Colorable E (A ∩ good n) k
  caught : ∀ n x, x ∉ good n → ∀ y, Step (B^n) x y → ∃ i, y ∈ cells n i

variable [Countable G]

theorem advance [StandardBorelSpace X] (ha : BorelAction G X) (t : Test B)
    (cuts : ∀ T : Set G, Test T → After E A T q k)
    (p : Guards (Fin q) G X) (n : ℕ) :
    ∃ r C Z, StepData B p r C ∧ MeasurableSet Z ∧ Colorable E (A ∩ Z) k ∧
      ∀ x, x ∉ Z → ∀ y, Step (B^n) x y → ∃ i, y ∈ C i := by
  let J := B^3
  let T := separation p.labels J 1
  have ht : Test T := separation_test p.test (t.pow 3) _
  obtain ⟨Z,gz,color⟩ := cuts _ ((t.pow n).sandwich ht)
  obtain ⟨U,gu,vis⟩ := Window.pull ha (t.pow n) gz
  obtain ⟨W,d,w,sub⟩ := gu.cuts
  let L (i) := Reach T (W i)
  let Y (i) := row (p.rel i) J 0 (L i)
  let R (i) := collect (p.rel i) J (L i)
  have gl (i) : Cells (Orbit G) (L i) := (w i).2.cells ha ht (w i).1
  have vl (i) : Visible (T^d) (L i) := (w i).2.visible ht
  have cells (i) (m) (h : m ≤ 1) : Cells (Orbit G) (row (p.rel i) J m (L i)) :=
    (p.valid i).row_cells ha p.test (t.pow 3) (ht.pow d) (gl i) (vl i) h reach_separated
  have val (i) : Guard (witness p.labels J (T^d) 1) (R i) :=
    (p.valid i).collect p.test (t.pow 3) (ht.pow d) (cells i _ le_rfl) (vl i)
  let r : Guards (Fin q) G X :=
    ⟨_,witness_test p.test (t.pow 3) (ht.pow d) 1,R,val⟩
  refine ⟨r,fun i => {x | Y i x x},Z,⟨fun i => (cells i 0 (by decide)).domain,?_,?_⟩,
    gz.meas,color,?_⟩
  · intro i x y u
    have c := cells i 0 (by decide)
    have a := (p.valid i).same c u
    refine ⟨?_,.inl u⟩
    rcases a with e | e
    · exact iff_of_true (c.left e) (c.right e)
    exact iff_of_false e.1 e.2
  · intro i x hx y e
    exact .inr ((p.valid i).grow_step (t.pow 3) (by decide : 0 < 1) e hx)
  intro x bad y e
  by_contra fail
  have u : y ∈ U := by
    apply sub
    refine remaining_iff.mpr ⟨mem_univ _,fun i h => fail ⟨i,?_⟩⟩
    exact (p.valid i).include_seed (t.pow 3) 0 (show L i y y from Reach.refl h)
  exact bad (vis y u x (e.symm (t.pow _)))

theorem data [StandardBorelSpace X] (ha : BorelAction G X) (t : Test B)
    (cuts : ∀ T : Set G, Test T → After E A T q k) : Nonempty (Data B E A q k) := by
  choose r C Z val m c h using advance ha t cuts
  let s := Nat.rec (motive := fun _ => Guards (Fin q) G X)
    (Guards.start _ _ _) (fun n p => r p n)
  exact ⟨s,fun n => C (s n) n,fun n => val (s n) n,fun n => Z (s n) n,
    fun n => m (s n) n,fun n => c (s n) n,fun n => h (s n) n⟩

namespace Data

variable (d : Data B E A q k) {i : Fin q}

def recurs (i : Fin q) (x : X) := ∀ n : ℕ, ∃ m ≥ n, x ∈ d.cells m i

def frequent := {x | ∃ i, d.recurs i x}

def divides (i : Fin q) (m : ℕ) (x : X) :=
  ∃ g ∈ B, ∃ h ∈ B, g • x ∈ d.cells m i ∧ h • x ∉ d.cells m i

def boundary (i : Fin q) := {x | ∃ m, d.divides i m x}

omit [Countable G] in
theorem measRecurs (i : Fin q) : Borel (d.recurs i) :=
  borel_all fun n => borel_ex fun m => (borel_const (n ≤ m)).and
    (show Borel (fun x => x ∈ d.cells m i) from (d.valid m).borel i)

omit [Countable G] in
theorem measFrequent : MeasurableSet d.frequent :=
  borel_ex d.measRecurs

theorem measDivides (ha : BorelAction G X) (i : Fin q) (m : ℕ) : Borel (d.divides i m) :=
  borel_ex fun g => (borel_const _).and <| borel_ex fun h => (borel_const _).and <|
    (Borel.and (ha g ((d.valid m).borel i)) (Borel.not (ha h ((d.valid m).borel i))))

theorem measBoundary (ha : BorelAction G X) (i : Fin q) : MeasurableSet (d.boundary i) :=
  borel_ex (d.measDivides ha i)

omit [Countable G] in
theorem persistent {n m : ℕ} (h : (d.guards n).rel i x y) (le : n ≤ m) :
    x ∈ d.cells m i ↔ y ∈ d.cells m i := by
  have v : (d.guards m).rel i x y := by
    induction m, le using Nat.le_induction with
    | base => exact h
    | succ j _ ih => exact ((d.valid j).keep _ _ _ ih).2
  exact ((d.valid m).keep _ _ _ v).1

omit [Countable G] in
theorem repeatAlong (ht : Test B) (e : Step B x y) (h : d.recurs i x) : d.recurs i y := by
  obtain ⟨n,_,u⟩ := h 0
  have p := (d.valid n).absorb i x u y (e.mono (ht.inc (by decide)))
  intro m
  obtain ⟨a,g,r⟩ := h (max m (n+1))
  exact ⟨a,(le_max_left _ _).trans g,(d.persistent p ((le_max_right _ _).trans g)).mp r⟩

omit [Countable G] in
theorem invariant (ht : Test B) (e : Step B x y) : x ∈ d.frequent ↔ y ∈ d.frequent :=
  ⟨fun ⟨i,h⟩ => ⟨i,d.repeatAlong ht e h⟩,fun ⟨i,h⟩ => ⟨i,d.repeatAlong ht (e.symm ht) h⟩⟩

omit [Countable G] in
theorem close {z w : X} (ht : Test B) (e : Step B x y)
    (a : Step B x z) (b : Step B y w) (h : z ∈ d.cells n i) :
    (d.guards (n+1)).rel i z w := by
  apply (d.valid n).absorb i z h
  rw [pow_succ,sq]
  exact (b.comp e).comp (a.symm ht)

omit [Countable G] in
theorem crossing {m : ℕ} (ht : Test B) (e : Step B x y)
    (a : d.divides i n x) (b : d.divides i m y) : m ≤ n := by
  by_contra! lt
  obtain ⟨g,hg,_,_,r,_⟩ := a
  obtain ⟨s,hs,u,hu,p,v⟩ := b
  have f : Step B x (g • x) := ⟨_,hg,rfl⟩
  have eq₁ := d.persistent (d.close ht e f ⟨_,hs,rfl⟩ r) lt
  have eq₂ := d.persistent (d.close ht e f ⟨_,hu,rfl⟩ r) lt
  exact v (eq₂.mp (eq₁.mpr p))

omit [Countable G] in
theorem linked (ht : Test B) (e : Step B x y) (h : d.divides i n x) :
    (d.guards (n+1)).rel i x y := by
  obtain ⟨g,hg,_,_,r,_⟩ := h
  have a : Step B x (g • x) := ⟨_,hg,rfl⟩
  have b := (d.guards (n+1)).valid i
  exact b.trans (b.symm (d.close ht (ht.refl x) a (ht.refl _) r))
    (d.close ht e a (ht.refl _) r)

omit [Countable G] in
theorem interior (ht : Test B) (e : Step B x y)
    (h : x ∉ d.boundary i) (u : x ∈ d.cells n i) : y ∈ d.cells n i := by
  by_contra m
  obtain ⟨g,hg,rfl⟩ := e
  exact h ⟨n,1,ht.one,g,hg,by rwa [one_smul],m⟩

omit [Countable G] in
theorem within (hyp : OnGuards G E A k) (i : Fin q) (n : ℕ) (sub : U ⊆ A)
    (linked : ∀ x ∈ U, ∀ y ∈ U, E x y → (d.guards (n+1)).rel i x y) :
    Colorable E U k := by
  obtain ⟨f,h,g⟩ := hyp _ _ (d.guards (n+1)).test ((d.guards (n+1)).valid i)
  exact ⟨_,h,fun x hx y hy e => g _ (sub hx) _ (sub hy) ⟨e,linked x hx y hy e⟩⟩

theorem repeatedColors (ha : BorelAction G X) (ht : Test B)
    (hyp : OnGuards G E A k) (ma : MeasurableSet A) (edge : ∀ x y, E x y → Step B x y)
    (i : Fin q) : Colorable E {x | x ∈ A ∧ d.recurs i x} (k+k) := by
  let R := {x | x ∈ A ∧ d.recurs i x}
  have m : MeasurableSet R := ma.inter (d.measRecurs i)
  have v := d.measBoundary ha i
  have c : Colorable E (R ∩ d.boundary i) k := by
    refine paste (P := fun x n => d.divides i n x) (d.measDivides ha i) ?_
      (fun _ h => h.2) (m.inter v) ?_
    · intro x hx y hy e n
      have ey := edge _ _ e
      obtain ⟨u,hu⟩ := hx.2
      obtain ⟨w,hw⟩ := hy.2
      refine ⟨fun a => ?_,fun a => ?_⟩
      · rw [le_antisymm (d.crossing ht (ey.symm ht) hw a) (d.crossing ht ey a hw)]
        exact hw
      rw [le_antisymm (d.crossing ht ey hu a) (d.crossing ht (ey.symm ht) a hu)]
      exact hu
    exact fun n => d.within hyp i n (fun _ h => h.1.1.1)
      (fun _ hx _ _ e => d.linked ht (edge _ _ e) hx.2)
  have a : Colorable E (R \ d.boundary i) k := by
    refine paste (P := fun x n => x ∈ d.cells n i)
      (fun n => (d.valid n).borel i) ?_ ?_ (m.diff v) ?_
    · intro x hx y hy e n
      exact ⟨d.interior ht (edge _ _ e) hx.2, d.interior ht ((edge _ _ e).symm ht) hy.2⟩
    · intro x hx
      obtain ⟨n,_,h⟩ := hx.1.2 0
      exact ⟨n,h⟩
    exact fun n => d.within hyp i n (fun _ h => h.1.1.1)
      (fun x hx y _ e => (d.valid n).absorb _ _ hx.2 _ ((edge x y e).mono (ht.inc (by decide))))
  exact restrictColor (joinColor (m.inter v) c a) fun x h => by
    by_cases r : x ∈ d.boundary i
    · exact .inl ⟨h,r⟩
    exact .inr ⟨h,r⟩

theorem frequentColors [Nonempty (Fin q)] (ha : BorelAction G X) (ht : Test B)
    (hyp : OnGuards G E A k) (ma : MeasurableSet A) (edge : ∀ x y, E x y → Step B x y) :
    Colorable E (A ∩ d.frequent) (k+k) := by
  refine paste (P := fun x i => d.recurs i x) d.measRecurs ?_
    (fun _ h => h.2) (ma.inter d.measFrequent) ?_
  · exact fun x _ y _ e _ => ⟨d.repeatAlong ht (edge x y e),d.repeatAlong ht ((edge x y e).symm ht)⟩
  exact fun i => restrictColor (d.repeatedColors ha ht hyp ma edge i) (fun _ h => ⟨h.1.1,h.2⟩)

/-- Each missed row contributes its height minus distance. Only fixed
word balls occur, so no proper metric on all orbits is needed. -/
def offer (l : ℕ) (x : X) := l = 0 ∨
  ∃ n, l ≤ n+1 ∧ x ∈ tube (B^(n+1-l)) (d.good n)ᶜ

theorem offerMeas (ha : BorelAction G X) (l : ℕ) : Borel (d.offer l) :=
  (borel_const _).or (borel_ex fun n =>
    (borel_const _).and (ha.tube _ (d.meas n).compl))

omit [Countable G] in
theorem oneApart (s : Step B x y) (u : d.offer n x) : d.offer (n-1) y := by
  rcases u with rfl|⟨m,p,z,a,v⟩
  · exact .inl rfl
  by_cases h : n = 0
  · exact .inl (by omega)
  refine .inr ⟨m,by omega,z,a,?_⟩
  rw [show m+1-(n-1) = 1+(m+1-n) by omega,pow_add,pow_one]
  exact s.comp v

omit [Countable G] in
theorem upper (ht : Test B) (hx : x ∉ d.frequent) : ∃ M, ∀ l, d.offer l x → l ≤ M := by
  have ev (i : Fin q) : ∃ n, ∀ m ≥ n, x ∉ d.cells m i := by
    by_contra! a
    exact hx ⟨i,a⟩
  choose N h using ev
  obtain ⟨k,b⟩ := (finite_range N).bddAbove
  refine ⟨k,fun l u => ?_⟩
  rcases u with rfl|⟨n,p,z,a,v⟩
  · omega
  by_cases e : l = 0
  · omega
  obtain ⟨i,w⟩ := d.caught n z a x (v.mono (pow_subset_pow_right ht.one (by omega)))
  have := b (mem_range_self i)
  by_contra! fail
  exact h i n (by omega) w

theorem level (ha : BorelAction G X) (ht : Test B) :
    ∃ f : X → ℕ, Fibers f ∧ (∀ x ∉ d.frequent, x ∈ d.good (f x)) ∧
    ∀ x ∉ d.frequent, ∀ y ∉ d.frequent, Step B x y → f x % 2 = f y % 2 → f x = f y := by
  let P (x : X) (s : ℕ) := x ∉ d.frequent → d.offer s x ∧ ∀ i, d.offer i x → i ≤ s
  have mp (s) : Borel fun x => P x s :=
    (Borel.not d.measFrequent).imp ((d.offerMeas ha s).and
      (borel_all fun i => (d.offerMeas ha i).imp (borel_const _)))
  have ex (x) : ∃ s, P x s := by
    by_cases h : x ∈ d.frequent
    · exact ⟨0,fun u => (u h).elim⟩
    obtain ⟨M,b⟩ := d.upper ht h
    let S := (Finset.range (M+1)).filter fun i => d.offer i x
    have mem (i) (v : d.offer i x) : i ∈ S :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (b i v)),v⟩
    have n : S.Nonempty := ⟨0,mem 0 (.inl rfl)⟩
    exact ⟨_,fun _ => ⟨(Finset.mem_filter.mp (S.max'_mem n)).2,fun i v =>
      S.le_max' i (mem i v)⟩⟩
  obtain ⟨f,m,a,_⟩ := chooseCode mp ex
  refine ⟨f,m,?_,?_⟩
  · intro x hx
    by_contra bad
    exact (Nat.not_succ_le_self _) ((a x hx).2 (f x+1)
      (.inr ⟨f x,le_rfl,x,bad,(ht.pow _).refl _⟩))
  intro x hx y hy s p
  have l := (a x hx).2 _ (d.oneApart (s.symm ht) (a y hy).1)
  have r := (a y hy).2 _ (d.oneApart s (a x hx).1)
  omega

theorem otherColors (ha : BorelAction G X) (ht : Test B)
    (ma : MeasurableSet A) (edge : ∀ x y, E x y → Step B x y) :
    Colorable E (A \ d.frequent) (k+k) := by
  obtain ⟨f,m,g,h⟩ := d.level ha ht
  let part (i : ℕ) := {x | x ∈ A \ d.frequent ∧ f x % 2 = i}
  have b (i) : MeasurableSet (part i) := (ma.diff d.measFrequent).inter
    (m.map (fun n => n % 2) i)
  have c (i) : Colorable E (part i) k := by
    refine paste (P := fun x n => f x = n) m ?_ (fun x _ => ⟨_,rfl⟩) (b i) ?_
    · intro x hx y hy e j
      rw [h x hx.1.2 y hy.1.2 (edge x y e) (hx.2.trans hy.2.symm)]
    intro n
    apply restrictColor (d.color n)
    intro x hx
    exact ⟨hx.1.1.1,hx.2 ▸ g x hx.1.1.2⟩
  apply restrictColor (joinColor (b 0) (c 0) (c 1))
  intro x hx
  rcases Nat.mod_two_eq_zero_or_one (f x) with u|u
  · exact .inl ⟨hx,u⟩
  exact .inr ⟨hx,u⟩

end Data
end Erase

theorem enlargeColor (c : Colorable E A k) (le : k ≤ n) : Colorable E A n := by
  obtain ⟨f,m,h⟩ := c
  obtain ⟨g,b,p⟩ := Fibers.cast (f := f) m le
  exact ⟨g,b,fun x hx y hy e t => h x hx y hy e ((p _ _).mp t)⟩

/-- Erase a bounded number of ambient cuts at a cost of one extra bit.
All edges in the domain are tested, including ones at points in infinitely
many cuts and ones outside their limsup. -/
theorem erase [Countable G] [StandardBorelSpace X] (ha : BorelAction G X)
    (ht : Test B) (ma : MeasurableSet A) (edge : ∀ x y, E x y → Step B x y)
    (hyp : OnGuards G E A k) (cuts : ∀ T : Set G, Test T → After E A T q k) :
    Colorable E A (k+k) := by
  obtain ⟨d⟩ := Erase.data ha ht cuts
  obtain ⟨f,m,h⟩ := d.otherColors ha ht ma edge
  cases isEmpty_or_nonempty (Fin q) with
  | inl empty =>
    exact ⟨_,m,fun x hx y hy => h x ⟨hx,fun ⟨i,_⟩ => isEmptyElim i⟩
      y ⟨hy,fun ⟨i,_⟩ => isEmptyElim i⟩⟩
  | inr nonempty =>
    obtain ⟨g,b,p⟩ := d.frequentColors ha ht hyp ma edge
    refine ⟨_,switch d.measFrequent b m,?_⟩
    intro x hx y hy e
    have w := d.invariant ht (edge _ _ e)
    by_cases v : x ∈ d.frequent
    · rw [ite_eq_left v,ite_eq_left (w.mp v)]
      exact p _ ⟨hx,v⟩ _ ⟨hy,w.mp v⟩ e
    rw [ite_eq_right v,ite_eq_right (mt w.mpr v)]
    exact h _ ⟨hx,v⟩ _ ⟨hy,mt w.mpr v⟩ e

end Weiss.Ordered
