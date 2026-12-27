import ArrayTest1794

/-! Flatten all rows of an arbitrary new decoder array into one function on the old index product, with the same real identification throughout. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1794.Extension.Internal.Ordinary.Total
open Cardinal EastonBV EastonBV.Name
universe u
variable {V C R g a b x y z : Obj.{u}}

variable {K M Q J D E F H S T W Y Z i j p q r s t f h : Obj.{u}}

variable {P B : Type (u+1)} [PartialOrder P] [CompleteBooleanAlgebra B]
  {e : Presentation P B} {k : P → Obj.{u}}
variable {A L U : Obj.{u}}

theorem Producer.evaluate_array (p : Producer V C R g e k) (ht : T ∈ V)
    (pr : Cartesian J A T) (hk : K ∈ V)
    (hl : L ∈ byNames V C g) (rules : FullFunctions (byNames V C g) A S L)
    (hw : W ∈ byNames V C g) (array : SetFunction J L W)
    (hf : F ∈ byNames V C g) (push : SetFunction A A F)
    (hh : H ∈ byNames V C g) (code : SetFunction K S H)
    (onto : ∀ b ∈ S, ∃ y ∈ K, pairSet y b ∈ H)
    (inj : ∀ b ∈ S, ∀ x ∈ K, ∀ y ∈ K, pairSet x b ∈ H → pairSet y b ∈ H → x.Equiv y) :
    ∃ Z ∈ byNames V C g, SetFunction T K Z ∧
      ∀ i ∈ J, ∀ t ∈ A, ∀ y ∈ K, Evaluate W F H (tag3 i t y) → tag3 i t y ∈ Z := by
  have old := PSet.subset_iff.mp p.old
  obtain ⟨_,hu,m⟩ := p.context.products (old ht) (old hk)
  obtain ⟨Z,hz,r⟩ := p.context.select hu hw hf hh hw _ (fun l => l.evalTest)
  have fn (i D) (u : pairSet i D ∈ W) : SetFunction A S D :=
    (rules _ (p.transitive hl (fn_output array u))).mp (fn_output array u)
  have read (i) (hi : i ∈ J) (t) (ht : t ∈ A) (y) (hy : y ∈ K) :
      tag3 i t y ∈ Z ↔ Evaluate W F H (tag3 i t y) :=
    (r _).trans (and_iff_right ((m _).mpr ⟨_,(pr _).mpr ⟨_,hi,_,ht,.refl _⟩,_,hy,.refl _⟩))
  refine ⟨_,hz,⟨fun _ h => (m _).mp ((r _).mp h).1,fun z h => ?_⟩,
    fun _ hi _ ht _ hy => (read _ hi _ ht _ hy).mpr⟩
  obtain ⟨i,hi,t,ha,e'⟩ := (pr _).mp h
  have eq (y) (hy : y ∈ K) : pairSet z y ∈ Z ↔
      ∃ D, pairSet i D ∈ W ∧ ∃ x, pairSet t x ∈ F ∧ ∃ b, pairSet y b ∈ H ∧ pairSet x b ∈ D :=
    (PSet.Mem.congr_left (pairSet_congr e' (.refl y))).trans ((read _ hi _ ha _ hy).trans eval_iff)
  constructor
  · obtain ⟨_,_,a⟩ := (array.2 _ hi).1
    obtain ⟨_,hx,b⟩ := (push.2 _ ha).1
    obtain ⟨_,hu,u⟩ := ((fn _ _ a).2 _ hx).1
    obtain ⟨_,hy,c⟩ := onto _ hu
    exact ⟨_,hy,(eq _ hy).mpr ⟨_,a,_,b,_,c,u⟩⟩
  · intro y hy z hz l n
    obtain ⟨_,a,_,b,_,c,u⟩ := (eq _ hy).mp l
    obtain ⟨_,a',_,b',_,c',u'⟩ := (eq _ hz).mp n
    have e₁ := (array.2 _ hi).2 _ (fn_output array a) _ (fn_output array a') a a'
    have e₂ := (push.2 _ ha).2 _ (fn_output push b) _ (fn_output push b') b b'
    have e₃ := ((fn _ _ a').2 _ (fn_output push b')).2 _ (fn_output code c) _ (fn_output code c')
      ((PSet.Mem.congr_right e₁).mp ((PSet.Mem.congr_left (pairSet_congr e₂ (.refl _))).mp u)) u'
    exact inj _ (fn_output code c') _ hy _ hz
      ((PSet.Mem.congr_left (pairSet_congr (.refl _) e₃)).mp c) c'

end IU1794.Extension.Internal.Ordinary.Total
end
