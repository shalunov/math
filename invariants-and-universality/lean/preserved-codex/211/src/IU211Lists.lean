import IU211Mix

/-! Literal complementary sections, Borel versions and countable enumerators. -/
open Set Function Filter MeasureTheory ProbabilityTheory Topology
open scoped ENNReal Topology Classical
noncomputable section
namespace InvariantsUniversality.RowCore
open InvariantsUniversality.RowPermutation

abbrev Family := Ω → Set C
abbrev Bank := ℕ → Ω → C

def tag (v : C) : C
  | 0 => true
  | i+1 => v i

def tail (v : C) : C := fun i => v (i+1)
def missing : C := fun _ => false
def padded (A : Family) (x : Ω) := insert missing (tag '' A x)

lemma tag_m : Measurable tag := by
  refine .of_eval fun i => ?_
  cases i
  · exact measurable_const
  · exact measurable_pi_apply _

lemma tail_m : Measurable tail := .of_eval fun _ => measurable_pi_apply _

lemma tag_mem {A : Family} {x : Ω} {v : C} : tag v ∈ padded A x ↔ v ∈ A x := by
  constructor
  · rintro (e|⟨w,h,e⟩)
    · exact Bool.noConfusion (congrFun e 0)
    · exact (show w = v from congrArg tail e) ▸ h
  · exact fun h => Or.inr ⟨v,h,rfl⟩

/-- The sequence need only enumerate the list typically.
The permanently present dummy may always be prepended at index zero. -/
structure Listed (L : Filter Ω) (A : Family) : Prop where
  count : ∀ x, (A x).Countable
  enum : ∃ k : Bank, (∀ n, Measurable (k n)) ∧
    ∀ᶠ x in L, range (fun n => k n x) = padded A x

def sectionList (L : Filter Ω) (A : Family) (S : Set ℕ) (x : Ω) : Set C :=
  {v | ∀ᶠ y in L, v ∈ A (mix S x y)}

def Graph (A : Family) := MeasurableSet {z : Ω × C | z.2 ∈ A z.1}

structure Version (A : Family) : Prop where
  graph : Graph A
  cover : ∃ b : Bank, (∀ n, Measurable (b n)) ∧ ∀ x v, v ∈ A x → ∃ n, b n x = v

structure Theory (L : Filter Ω) : Prop where
  push : ∀ (S : Set ℕ) {p : Ω → Prop}, (∀ᶠ x in L, p x) →
    ∀ᶠ x in L, ∀ᶠ y in L, p (mix S x y)
  pull : ∀ (S : Set ℕ) {p : Ω → Prop}, MeasurableSet {x | p x} →
    (∀ᶠ x in L, ∀ᶠ y in L, p (mix S x y)) → ∀ᶠ x in L, p x
  quant : ∀ p : (Ω × C) × Ω → Prop, MeasurableSet {z | p z} →
    MeasurableSet {x | ∀ᶠ y in L, p (x,y)}
  atoms : ∀ k : Ω × Ω → C, Measurable k → ∃ b : Bank, (∀ n, Measurable (b n)) ∧
    ∀ x v, (∃ᶠ y in L, k (x,y) = v) → ∃ n, b n x = v

lemma mAll {X I : Type} [MeasurableSpace X] [Countable I] {P : X → I → Prop}
    (m : ∀ i, MeasurableSet {x | P x i}) : MeasurableSet {x | ∀ i, P x i} := by
  rw [ofPred_forall]
  exact MeasurableSet.iInter m

lemma mEx {X I : Type} [MeasurableSpace X] [Countable I] {P : X → I → Prop}
    (m : ∀ i, MeasurableSet {x | P x i}) : MeasurableSet {x | ∃ i, P x i} := by
  rw [ofPred_exists]
  exact MeasurableSet.iUnion m

variable {L : Filter Ω} {A B : Family} {k : Bank} {S T : Set ℕ}

lemma Graph.test {X : Type} [MeasurableSpace X] (g : Graph A) {f : X → Ω} {v : X → C}
    (mf : Measurable f) (mv : Measurable v) : MeasurableSet {x | v x ∈ A (f x)} :=
  (mf.prodMk mv) g

lemma Version.count (a : Version A) (x : Ω) : (A x).Countable := by
  obtain ⟨b,_,h⟩ := a.cover
  exact (countable_range fun n => b n x).mono fun v hv => h x v hv

def readList (k : Bank) (x : Ω) := {v | ∃ n, k n x = tag v}

lemma read_version (mk : ∀ n, Measurable (k n)) : Version (readList k) := by
  constructor
  · exact mEx (P := fun z : Ω × C => fun n => k n z.1 = tag z.2) fun n =>
      measurableSet_eq_fun ((mk n).comp measurable_fst) (tag_m.comp measurable_snd)
  · refine ⟨fun n => tail ∘ k n,fun n => tail_m.comp (mk n),?_⟩
    rintro x v ⟨n,h⟩
    exact ⟨n,congrArg tail h⟩

lemma read_eq (e : ∀ᶠ x in L, range (fun n => k n x) = padded A x) :
    ∀ᶠ x in L, readList k x = A x := by
  filter_upwards [e] with x hx
  ext v
  change tag v ∈ range (fun n => k n x) ↔ _
  rw [hx,tag_mem]

lemma sec_congr (t : Theory L) (S : Set ℕ) (h : ∀ᶠ x in L, A x = B x) :
    ∀ᶠ x in L, sectionList L A S x = sectionList L B S x := by
  filter_upwards [t.push S h] with x hx
  ext v
  exact eventually_congr (hx.mono fun y hy => by rw [hy])

lemma sec_dep (L : Filter Ω) (A : Family) (S : Set ℕ) :
    DependsOn (sectionList L A S) S := by
  intro x y h
  have e : mix S x = mix S y := by
    funext z i
    by_cases hi : i ∈ S
    · simp [mix,hi,h i hi]
    · simp [mix,hi]
  simp only [sectionList,e]

lemma sec_mix (h : S ⊆ T) (L : Filter Ω) (A : Family) (x y : Ω) :
    sectionList L A S (mix T x y) = sectionList L A S x :=
  sec_dep L A S fun i hi => by simp [mix,h hi]

variable [CountableInterFilter L] [L.NeBot]

lemma Version.sec (a : Version A) (t : Theory L) (S : Set ℕ) :
    Version (sectionList L A S) := by
  constructor
  · exact t.quant (fun z => z.1.2 ∈ A (mix S z.1.1 z.2))
      (a.graph.test (mix_meas S measurable_fst.fst measurable_snd) measurable_fst.snd)
  obtain ⟨b,m,c⟩ := a.cover
  choose d md hd using fun n => t.atoms (fun z => b n (mix S z.1 z.2))
    ((m n).comp (mix_cont S).measurable)
  obtain ⟨u,hu⟩ := exists_surjective_nat (ℕ × ℕ)
  refine ⟨fun i => d (u i).1 (u i).2,fun _ => md ..,?_⟩
  intro x v hv
  have hit : ∃ n, ∃ᶠ y in L, b n (mix S x y) = v := by
    by_contra! hn
    have no : ∀ᶠ y in L, ∀ n, b n (mix S x y) ≠ v := eventually_countable_forall.mpr hn
    obtain ⟨y,h,e⟩ := (no.and hv).exists
    obtain ⟨n,en⟩ := c _ _ e
    exact h n en
  obtain ⟨n,h⟩ := hit
  obtain ⟨j,e⟩ := hd n x v h
  obtain ⟨i,ei⟩ := hu (n,j)
  exact ⟨i,by simp only [ei]; exact e⟩

/-- Borel enumeration on S, retaining exactly actual values, including for empty lists. -/
def OnRows (L : Filter Ω) (A : Family) (S : Set ℕ) :=
  ∃ b : Bank, (∀ n, Measurable (b n) ∧ DependsOn (b n) S) ∧
    ∀ᶠ x in L, range (fun n => b n x) = padded A x

omit [CountableInterFilter L] [L.NeBot] in
lemma Version.enumerate (a : Version A) (d : DependsOn A S) :
    OnRows L A S := by
  obtain ⟨b,m,c⟩ := a.cover
  let r (x : Ω) := mix S x default
  have mr : Measurable r := mix_meas S measurable_id measurable_const
  have eq (x) : A (r x) = A x := d fun i hi => by simp [r,mix,hi]
  let w (n : ℕ) (x : Ω) := if b n (r x) ∈ A (r x) then tag (b n (r x)) else missing
  let k : Bank := fun n => Nat.casesOn n (fun _ => missing) w
  refine ⟨k,?_,Eventually.of_forall fun x => ?_⟩
  · rintro (_|n)
    · exact ⟨measurable_const,fun _ _ _ => rfl⟩
    · refine ⟨Measurable.ite (a.graph.test mr ((m n).comp mr))
        (tag_m.comp ((m n).comp mr)) measurable_const,?_⟩
      intro x y h
      have e : r x = r y := by
        funext i
        by_cases hi : i ∈ S
        · simp [r,mix,hi,h i hi]
        · simp [r,mix,hi]
      change w n x = w n y
      simp [w,e]
  · rw [show padded A x = padded A (r x) by simp [padded,eq]]
    ext v
    constructor
    · rintro ⟨(_|n),rfl⟩
      · exact Or.inl rfl
      · change w n x ∈ padded A (r x)
        unfold w
        split
        · exact tag_mem.mpr ‹_›
        · exact Or.inl rfl
    · rintro (rfl|⟨v,hv,rfl⟩)
      · exact ⟨0,rfl⟩
      · obtain ⟨n,hn⟩ := c _ _ hv
        exact ⟨n+1,show w n x = tag v by simp [w,hn,hv]⟩

lemma conditional_versions (a : Listed L A) (t : Theory L) (S : Set ℕ) :
    OnRows L (sectionList L A S) S := by
  obtain ⟨k,m,e⟩ := a.enum
  obtain ⟨b,mb,h⟩ := ((read_version m).sec t S).enumerate (L := L) (sec_dep ..)
  refine ⟨b,mb,?_⟩
  filter_upwards [h,sec_congr t S (read_eq e)] with x hx ex
  simp only [hx,padded,ex]

end InvariantsUniversality.RowCore
