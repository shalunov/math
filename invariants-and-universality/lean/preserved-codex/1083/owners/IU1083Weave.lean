import IU1083Product

/-! Interleaving and the actual common valuation extension. -/
noncomputable section
namespace IU1083

open IU1082 IUActualGroundForcing ZFSet MeasureTheory PiNat
open InvariantsUniversality.JPCube (Cantor fairHaar)
open scoped Classical

variable {M N : Z} {c d : Cantor}

def weave (x y : Cantor) : Cantor := fun i =>
  if i % 2 = 0 then x (i/2) else y (i/2)
def evens (z : Cantor) : Cantor := fun i => z (2*i)
def odds (z : Cantor) : Cantor := fun i => z (2*i+1)

theorem even_at (x y : Cantor) (i : ℕ) : weave x y (2*i) = x i := by
  simp [weave]
theorem odd_at (x y : Cantor) (i : ℕ) : weave x y (2*i+1) = y i := by
  simp [weave,show (2*i+1)/2 = i by omega]
theorem unweave (z : Cantor) : weave (evens z) (odds z) = z := by
  funext i
  unfold weave evens odds
  split <;> exact congrArg z (by omega)

def pad (w : Word) : Cantor := prependWord w (fun _ => false)
def first (x : Cantor) (n : ℕ) := (res x n).reverse

theorem starts (x : Cantor) (n : ℕ) : x ∈ wordCylinder (first x n) := by
  rw [first,wordCylinder_reverse_res]; exact self_mem_cylinder _ _
theorem size_first (x : Cantor) (n : ℕ) : (first x n).length = n := by simp [first]

theorem prefix_first {x : Cantor} {s : Word} {n : ℕ} (h : x ∈ wordCylinder s)
    (k : s.length ≤ n) : s <+: first x n := by
  rcases prefix_or_prefix_of_mem_wordCylinder h (starts x n) with u | u
  · exact u
  · rw [u.eq_of_length_le (by rwa [size_first])]

theorem lift_word {a b v : Word} {x y x' y' : Cantor}
    (ha : v.length ≤ a.length) (hb : v.length ≤ b.length)
    (hx : x ∈ wordCylinder a) (hy : y ∈ wordCylinder b)
    (hx' : x' ∈ wordCylinder a) (hy' : y' ∈ wordCylinder b)
    (h : weave x y ∈ wordCylinder v) : weave x' y' ∈ wordCylinder v := by
  apply mem_wordCylinder_iff.mpr
  intro i hi
  rw [← mem_wordCylinder_iff.mp h i hi]
  unfold weave
  split
  · rw [mem_wordCylinder_iff.mp hx' _ (by omega),mem_wordCylinder_iff.mp hx _ (by omega)]
  · rw [mem_wordCylinder_iff.mp hy' _ (by omega),mem_wordCylinder_iff.mp hy _ (by omega)]

def woven (D : Z) : Z := pairSep (fun p q => ∃ a b v : Word,
    tag a = p ∧ tag b = q ∧ tag v ∈ D ∧ v.length ≤ a.length ∧ v.length ≤ b.length ∧
    weave (pad a) (pad b) ∈ wordCylinder v) words words

theorem weave_generic (h : Mutual M c d) (hw : ∀ D ∈ M, woven D ∈ M) :
    Cohen M (weave c d) := by
  intro D hD _ dense
  have ref : Refines (woven D) := by
    intro s t
    let n := 2*(s.length+t.length)
    let u := first (weave (pad s) (pad t)) n
    obtain ⟨v,hv,e⟩ := dense u
    have hlen : n ≤ v.length := by simpa only [u,size_first] using hv.length_le
    have hm : pad v ∈ wordCylinder v := prependWord_mem_wordCylinder _ _
    have eq (i : ℕ) (hi : i < n) : pad v i = weave (pad s) (pad t) i := by
      have k : i < u.length := by rwa [show u.length = n from size_first _ _]
      exact (mem_wordCylinder_iff.mp (hv.wordCylinder_subset hm) i k).trans
        (mem_wordCylinder_iff.mp (starts _ _) i k).symm
    let x := evens (pad v)
    let y := odds (pad v)
    have hx : x ∈ wordCylinder s := by
      apply mem_wordCylinder_iff.mpr
      intro i hi
      unfold x evens
      rw [eq _ (by unfold n; omega),even_at,pad,prependWord_apply_of_lt hi]
    have hy : y ∈ wordCylinder t := by
      apply mem_wordCylinder_iff.mpr
      intro i hi
      unfold y odds
      rw [eq _ (by unfold n; omega),odd_at,pad,prependWord_apply_of_lt hi]
    let a := first x v.length
    let b := first y v.length
    have ha : v.length ≤ a.length := (size_first ..).ge
    have hb : v.length ≤ b.length := (size_first ..).ge
    refine ⟨a,b,prefix_first hx (by unfold n at hlen; omega),
      prefix_first hy (by unfold n at hlen; omega),mem_pairSep.mpr
        ⟨_,tag_mem a,_,tag_mem b,rfl,a,b,v,rfl,rfl,e,ha,hb,?_⟩⟩
    exact lift_word ha hb (starts x _) (starts y _) (prependWord_mem_wordCylinder _ _)
      (prependWord_mem_wordCylinder _ _) (by unfold x y; rwa [unweave])
  obtain ⟨s,t,hs,ht,hst⟩ := h _ (hw _ hD) (by
    intro z hz
    obtain ⟨_,hx,_,hy,rfl,_⟩ := mem_pairSep.mp hz
    exact pair_mem_prod.mpr ⟨hx,hy⟩) ref
  obtain ⟨_,_,_,_,e,a,b,v,rfl,rfl,hv,ha,hb,k⟩ := mem_pairSep.mp hst
  obtain ⟨e₁,e₂⟩ := pair_inj.mp e
  obtain rfl := tag_inj e₁
  obtain rfl := tag_inj e₂
  exact ⟨v,lift_word ha hb (prependWord_mem_wordCylinder _ _) (prependWord_mem_wordCylinder _ _)
    hs ht k,hv⟩

/-- Set recursion on child entries. The parameter T is just a set,
with no genericity hypothesis. -/
structure Computation (T F : Z) : Prop where
  down : ∀ a b, pair a b ∈ F → ∀ u p, pair u p ∈ a → p ∈ T → ∃ v, pair u v ∈ F
  step : ∀ a b, pair a b ∈ F → ∀ z, z ∈ b ↔
    ∃ u p, pair u p ∈ a ∧ p ∈ T ∧ pair u z ∈ F

def prefixSet (r : Z) : Z := words.sep fun p => ∃ s : Word, tag s = p ∧
  ∀ i, ∀ h : i < s.length, nat i ∈ r ↔ s[i] = true

def digits (T : Z) : Z := ZFSet.omega.sep fun k => ∃ i, k = nat i ∧
  ∃ s : Word, tag s ∈ T ∧ ∃ h : i < s.length, s[i] = true

/-- Ordinary recursion and arithmetic on sets already inside a model. -/
structure Calc (U : Z) : Prop where
  trans : U.IsTransitive
  pre : ∀ r ∈ U, prefixSet r ∈ U
  read : ∀ T ∈ U, digits T ∈ U
  split : ∀ z, real z ∈ U → real (evens z) ∈ U ∧ real (odds z) ∈ U
  combine : ∀ x y, real x ∈ U → real y ∈ U → real (weave x y) ∈ U
  recursion : ∀ T ∈ U, ∀ a ∈ U, ∃ F ∈ U, Computation T F ∧ ∃ b ∈ U, pair a b ∈ F

theorem prefixSet_eq (B : Base M) (x : Cantor) :
    prefixSet (real x) = filterSet B.P (branch x) := by
  apply ZFSet.ext
  intro z
  constructor
  · intro h
    obtain ⟨_,s,rfl,k⟩ := mem_sep.mp h
    apply (mem_filterSet B.P _ (node s)).mpr
    exact branch_iff.mpr (mem_wordCylinder_iff.mpr fun i hi =>
      Bool.eq_iff_iff.mpr ((mem_real _ _).symm.trans (k i hi)))
  · intro h
    obtain ⟨⟨p,hp⟩,rfl⟩ := mem_range.mp h
    obtain ⟨s,rfl⟩ := nodes p
    exact mem_sep.mpr ⟨tag_mem s,s,rfl,fun i hi =>
      (mem_real _ _).trans (by rw [mem_wordCylinder_iff.mp (branch_iff.mp hp) i hi])⟩

theorem digits_eq (x : Cantor) : digits (prefixSet (real x)) = real x := by
  apply ZFSet.ext
  intro z
  constructor
  · intro hz
    obtain ⟨_,i,rfl,s,hs,h,e⟩ := mem_sep.mp hz
    obtain ⟨_,t,k,l⟩ := mem_sep.mp hs
    obtain rfl := tag_inj k
    exact (l i h).mpr e
  · intro hz
    obtain ⟨⟨i,hi⟩,rfl⟩ := mem_range.mp hz
    have k := mem_wordCylinder_iff.mp (starts x (i+1))
    refine mem_sep.mpr ⟨nat_omega i,i,rfl,first x (i+1),mem_sep.mpr ⟨tag_mem _,_,rfl,
      fun j hj => (mem_real x j).trans (by rw [k j hj])⟩,?_,?_⟩
    · rw [size_first]; omega
    · rwa [← k]

theorem adjoin (B : Base M) (h : Cohen M c) (A : Calc (B.ext c)) :
    Adjoins M c (B.ext c) := by
  have g := h.generic B
  have ht := filterSet_mem_extension B.P (B.model.checkFragment B.P) g
  rw [← prefixSet_eq] at ht
  exact ⟨B,h,g,rfl,(digits_eq c) ▸ A.read _ ht⟩

theorem eval_eq (B : Base M) {F : Z} (h : Computation (filterSet B.P (branch c)) F)
    (a b : Z) (he : pair a b ∈ F) : b = val B.P (branch c) a := by
  apply ZFSet.ext
  intro z
  rw [h.step _ _ he,mem_val B.P (branch c) a z]
  constructor
  · rintro ⟨u,p,hu,hp,k⟩
    obtain ⟨q,rfl⟩ := mem_range.mp hp
    exact ⟨u,q.val,hu,q.property,eval_eq B h _ _ k⟩
  · rintro ⟨u,p,hu,hp,rfl⟩
    have ht := (mem_filterSet B.P _ _).mpr hp
    obtain ⟨v,hv⟩ := h.down a b he u p.val hu ht
    exact ⟨u,p.val,hu,ht,(eval_eq B h u v hv) ▸ hv⟩
termination_by a.rank
decreasing_by all_goals exact child_rank hu

theorem least (B : Base M) (A : Calc N) (h : M ⊆ N) (hc : real c ∈ N) :
    B.ext c ⊆ N := by
  intro z hz
  obtain ⟨a,ha,_,rfl⟩ := (mem_extension ..).mp hz
  have t := A.pre _ hc
  rw [prefixSet_eq B] at t
  obtain ⟨F,_,k,b,hb,he⟩ := A.recursion _ t _ (h ha)
  rw [← eval_eq B k a b he]
  exact hb

theorem Base.sub (B : Base M) (h : Cohen M c) : M ⊆ B.ext c :=
  ground_subset_extension B.P (B.model.checkFragment B.P) (h.generic B)

theorem iterated (B : Base M) (C : Base (B.ext c)) (hc : Cohen M c)
    (hd : Cohen (B.ext c) d) (hz : Cohen M (weave c d))
    (u : Calc (B.ext c)) (v : Calc (C.ext d)) (w : Calc (B.ext (weave c d))) :
    C.ext d = B.ext (weave c d) := by
  have hcm := (adjoin B hc u).choose_spec.2.2.2
  have hdm := (adjoin C hd v).choose_spec.2.2.2
  have hzm := (adjoin B hz w).choose_spec.2.2.2
  have sp := w.split _ hzm
  rw [show evens (weave c d) = c from funext (even_at c d),
    show odds (weave c d) = d from funext (odd_at c d)] at sp
  have left := least B w (B.sub hz) sp.1
  have hm : M ⊆ C.ext d := fun _ h => C.sub hd (B.sub hc h)
  exact ZFSet.ext fun _ => ⟨fun h => least C w left sp.2 h,
    fun h => least B v hm (v.combine c d (C.sub hd hcm) hdm) h⟩

end IU1083
