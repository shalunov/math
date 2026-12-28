module

public import Charts

/-!
Plan one bounded number of colors per round using packing in the
group. The d+1 rounds need only the monotonicity of detected leading
indices in the stabilizer. The centers and colors are chosen afresh.
-/
@[expose] public section
noncomputable section
namespace Weiss.Box
open Classical Set
open scoped Pointwise

variable {d n p q k s b : ℕ} {G X : Type*} [Group G] [MulAction G X]
    {S T D B : Set G} {A Y Z : Set X} {W : Fin q → Set X} {m : Scheme G d}
    [MeasurableSpace X] [StandardBorelSpace X] [Countable G]

structure Stages (S T B : Set G) (D U : ℕ → Set G)
    (Y : Set X) (p q : ℕ) : Prop where
  bounds : ∀ j, j < p → Bounds S T (D j)
  sub : ∀ j, j < p → D j ⊆ B
  inside : ∀ j, j < p → D j ⊆ U j
  test : ∀ j, j < p → Test (U j)
  later : ∀ j, j < p → U j ^ 40 ⊆ D (j+1)
  patch : ∀ j, j < p → ∀ x ∈ Y, Local S (D j) (U j) B x q

theorem process (ha : BorelAction G X) (my : MeasurableSet Y) (ht : Test B)
    (pack : (B^31).ncard ≤ B.ncard*p) {D U : ℕ → Set G}
    (v : Stages S T B D U Y (p+1) q) (a : Assembled S T (D 0) A W) :
    ∃ V : Fin q → Set X, Assembled S T (D (p+1)) (A ∪ Y) V := by
  obtain ⟨Z,sub,mz,ind,cov⟩ := (ha.adj (ht.pow 2)).mis my
  have card (x : X) (_ : x ∈ Z) : {y | y ∈ Z ∧ Adj (B^30) x y}.ncard ≤ p := by
    refine ind.count (fun _ h => h.1) B (B^30) ht (ht.pow _) (by rw [sq]) x
      (fun _ h => h.2.1) ?_
    rwa [← pow_succ']
  obtain ⟨f,mf,good⟩ := (ha.adj (ht.pow 30)).color mz card
  let Z' (j : ℕ) := {z | z ∈ Z ∧ (f z).val = j}
  let R (j : ℕ) := tube (B^2) {z | z ∈ Z ∧ (f z).val < j}
  have advance (j : ℕ) (hj : j ≤ p+1) : ∃ H : Fin q → Set X, Assembled S T (D j) (A ∪ R j) H := by
    induction j with
    | zero =>
      exact ⟨W,a.enlarge (by
        rintro x (h|⟨_,⟨_,u⟩,_⟩)
        · exact h
        exact (Nat.not_lt_zero _ u).elim) Subset.rfl⟩
    | succ j ih =>
      obtain ⟨w,b⟩ := ih (by omega)
      have l : j < p+1 := hj
      have meas : MeasurableSet (Z' j) := mz.inter
        ((show Fibers f from mf).map Fin.val j)
      have sep : Indep (Adj (B^30)) (Z' j) :=
        fun _ hx _ hy e => good _ hx.1 _ hy.1 e (Fin.ext (hx.2.trans hy.2.symm))
      obtain ⟨N,u⟩ := patchUnion ha ht (v.bounds j l).test (v.sub j l) meas sep
        (fun x hx => v.patch j l x (sub hx.1))
      have e := b.next ha (v.bounds j l) u (v.test j l) (v.inside j l) Subset.rfl
      refine ⟨_,e.enlarge ?_ (v.later j l)⟩
      rintro x (h|⟨y,⟨hy,s⟩,z⟩)
      · exact .inl (.inl h)
      rcases (Nat.le_of_lt_succ s).eq_or_lt with q|q
      · exact .inr ⟨y,⟨hy,q⟩,z⟩
      exact .inl (.inr ⟨y,⟨hy,q⟩,z⟩)
  obtain ⟨_,a'⟩ := advance _ le_rfl
  refine ⟨_,a'.enlarge (union_subset_union Subset.rfl ?_) Subset.rfl⟩
  intro x hx
  rcases cov x hx with m|⟨y,hy,e⟩
  · exact ⟨x,⟨m,(f x).isLt⟩,(ht.pow _).refl x⟩
  exact ⟨y,⟨hy,(f y).isLt⟩,e.1.symm (ht.pow _)⟩

def good (m : Scheme G d) (s b : ℕ) : Set X :=
  {x | Gap m (MulAction.stabilizer G x) s b}

omit [Countable G] in
theorem measGood (ha : BorelAction G X) (m : Scheme G d) (s b : ℕ) :
    MeasurableSet (good m s b : Set X) := by
  have a (i : Fin d) (r : ℕ) : Borel fun x : X => Flag m (MulAction.stabilizer G x) r i :=
    borel_ex fun z => (borel_const _).and ((borel_const _).and
      ((borel_equal.pull (ha (m.eval z)) measurable_id).and (borel_const _)))
  exact borel_all fun i => (a i b).imp (a i s)

omit [Countable G] [StandardBorelSpace X] [MeasurableSpace X] in
theorem gapCover (m : Scheme G d) (t : ℕ → ℕ) (p : ∀ j, t j ≤ t (j+1)) (x : X) :
    ∃ j < d+1, x ∈ good m (t j) (t (j+1)) := by
  let K := MulAction.stabilizer G x
  let A (j) := {i | Flag m K (t j) i}
  by_contra! bad
  have inc (j) (l : j < d+1) : A j ⊂ A (j+1) :=
    ⟨fun _ w => Flag.weaken w (p j),fun w => bad j l fun _ h => w h⟩
  have count (j) (l : j ≤ d+1) : j ≤ (A j).ncard := by
    induction j with
    | zero => omega
    | succ j ih =>
      exact (Nat.succ_le_succ (ih (by omega))).trans (ncard_lt_ncard (inc j l) (toFinite _))
  have u := (count _ le_rfl).trans (ncard_le_card _)
  rw [Nat.card_fin] at u
  omega

def Sweep (m : Scheme G d) (S T : Set G) (q : ℕ) (X : Type*)
    [MulAction G X] [MeasurableSpace X] (s b : ℕ) :=
  ∀ (A : Set X) (W : Fin q → Set X) (D : Set G), D ⊆ ball m s → Assembled S T D A W →
    ∃ (V : Fin q → Set X) (E : Set G),
      E ⊆ ball m b ∧ Assembled S T E (A ∪ good m s b) V

omit [Countable G] [StandardBorelSpace X] in
theorem allRounds (m : Scheme G d) {t : ℕ → ℕ} (p : ∀ j, t j ≤ t (j+1))
    (run : ∀ j, Sweep m S T q X (t j) (t (j+1))) :
    ∃ (V : Fin q → Set X) (E : Set G), E ⊆ ball m (t (d+1)) ∧
      Assembled S T E univ V := by
  let Y (j) := (good m (t j) (t (j+1)) : Set X)
  have a (j : ℕ) : ∃ (V : Fin q → Set X) (E : Set G), E ⊆ ball m (t j) ∧
      Assembled S T E (pieces Y j) V := by
    induction j with
    | zero =>
      rw [show pieces Y 0 = ∅ by simp [pieces]]
      exact ⟨_,∅,empty_subset _,Assembled.start _ _ _⟩
    | succ j ih =>
      obtain ⟨V,E,u,h⟩ := ih
      obtain ⟨W,D,w,s⟩ := run j _ _ _ u h
      refine ⟨W,D,w,s.enlarge ?_ Subset.rfl⟩
      intro x hx
      obtain ⟨i,b,v⟩ := mem_iUnion₂.mp hx
      rcases (Nat.le_of_lt_succ b).eq_or_lt with rfl|l
      · exact .inr v
      exact .inl (mem_iUnion₂.mpr ⟨i,l,v⟩)
  obtain ⟨V,E,u,h⟩ := a (d+1)
  refine ⟨V,E,u,h.enlarge ?_ Subset.rfl⟩
  intro x _
  obtain ⟨j,r,v⟩ := gapCover m t p x
  exact mem_iUnion₂.mpr ⟨j,r,v⟩

omit [Countable G] [StandardBorelSpace X] in
theorem sweeps (m : Scheme G d) (k : ℕ) (p : 2 ≤ s) (l : 0 < k)
    (run : ∀ b ≥ s, Sweep m S T q X b (b^k)) :
    ∃ D : ℕ, D ≤ (2*s^(k^(d+1))+1)^d ∧ ∃ V : Fin q → Set X,
      Weiss.Barrier S T D univ V := by
  let t (i : ℕ) := s^(k^i)
  have a (i) : s ≤ t i := self_power p (pow_pos l i)
  have n (i) : t (i+1) = (t i)^k := by unfold t; rw [pow_succ k i,pow_mul]
  have mono (i) : t i ≤ t (i+1) := by rw [n]; exact self_power (p.trans (a i)) l
  obtain ⟨W,D,u,b⟩ := allRounds m (t := t) mono (q := q)
    (fun i => by rw [n]; exact run _ (a i))
  have lim := size_bound d (t (d+1))
  have v := lim.1.image m.eval
  exact ⟨D.ncard,(ncard_le_ncard u v).trans ((ncard_image_le lim.1).trans lim.2),_,
    b.finish (v.subset u) MeasurableSet.univ⟩

end Weiss.Box
