import IU611Readouts

/-! Internally well-founded infinity-Borel codes, their first-order
interpretation and uniqueness of evaluation. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

open IU16410
namespace IU611
universe u
variable {M : Sets.{u}} [z : ZF M]

local infixl:80 " ◃ " => get M
open F T
variable {B f x y : M.obj}
variable {a r d g t e i j : M.obj}

namespace F

def word (d s ω : Nat) :=
  ex (conj (.mem 0 (ω+1)) (func (s+1) 0 (d+1)))
def child (d s t ω : Nat) :=
  conj (sub s t) (ex (conj (.mem 0 (ω+1)) (conj (func (s+1) 0 (d+1))
    (ex (conj (next 0 1) (func (t+2) 0 (d+2)))))))

theorem wordH {s : Nat → M.obj} {d i ω : Nat} (h : s ω = M.omega) :
    Formula.holds M.mem s (word d i ω) ↔ Word M (s d) (s i) := by
  simp [word,Word,push,h]
theorem childH {s : Nat → M.obj} {d i j ω : Nat} (h : s ω = M.omega) :
    Formula.holds M.mem s (child d i j ω) ↔ Child M (s d) (s i) (s j) := by
  simp [child,Child,push,h]

/-- Reading from the head of the environment: neg, labels, leaf, tree,
branching ordinal, set of reals to be coded, followed by params. -/
def syntaxClause : Formula :=
  let nodes := Formula.all (.imp (.mem 0 4) (word 5 0 7))
  let closed := Formula.all (.imp (.mem 0 4) (.all (.imp (word 6 0 8)
    (.imp (sub 0 1) (.mem 0 5)))))
  let wf := Formula.all (.imp (sub 0 4) (.imp (neg (blank 0))
    (ex (conj (.mem 0 1) (.all (.imp (.mem 0 2) (neg (child 7 1 0 9))))))))
  let leaves := Formula.all (.imp (.mem 0 3)
    (conj (ex (conj (edge 3 1 0) (word 8 0 8))) (.all (.imp (.mem 0 5)
      (neg (child 6 1 0 8))))))
  let unary := Formula.all (.imp (.mem 0 1) (conj (neg (.mem 0 3))
    (ex (conj (.mem 0 5) (conj (child 6 1 0 8)
      (.all (.imp (.mem 0 6) (.imp (child 7 2 0 9) (.eq 0 1)))))))))
  conj (ord 4) (conj (.mem 7 3) (conj nodes (conj closed (conj wf
    (conj (sub 2 3) (conj (sub 0 3) (conj (graphOn 1 2) (conj leaves unary))))))))

def treeEnv (M : Sets.{u}) (a d t l f n : M.obj) :=
  push n (push f (push l (push t (push d (push a (params M))))))

theorem syntaxH (a d t l f n : M.obj) :
    Formula.holds M.mem (treeEnv M a d t l f n) syntaxClause ↔ SyntaxTree M d t l f n := by
  simp only [syntaxClause,conjH,ordH,memH,allH,impH,exH,negH,blankH,subH,edgeH,
    graphOnH,eqH,word,child,funcH,nextH,treeEnv,push,params,SyntaxTree,Word,Child]
  simp only [exists_eq_left]
  iterate 8
    apply and_congr_right
    intro h
  apply and_congr_left
  intro _
  apply forall_congr'
  intro x
  apply forall_congr'
  intro hx
  apply and_congr_left
  intro _
  constructor
  · rintro ⟨y,hy,h'⟩
    exact (val h hy).2 ▸ h'
  exact fun h' => ⟨_,h.2 x hx,h'⟩

def evaluationClause : Formula :=
  let label := conj (.mem 0 5) (ex (conj (edge 5 1 0) (sub 0 3)))
  let no := conj (.mem 0 3) (ex (conj (.mem 0 7)
    (conj (child 8 1 0 10) (neg (.mem 0 2)))))
  let someChild := conj (neg (.mem 0 5)) (conj (neg (.mem 0 3))
    (ex (conj (.mem 0 7) (conj (child 8 1 0 10) (.mem 0 2)))))
  conj (sub 0 5) (.all (.imp (.mem 0 6) (iffP (.mem 0 1)
    (disj label (disj no someChild)))))

theorem evaluationH {a d t l f n x v : M.obj} (hg : GraphOn M f l) :
    Formula.holds M.mem (push v (push x (treeEnv M a d t l f n))) evaluationClause ↔
      Evaluation M d t l f n x v := by
  simp only [evaluationClause,conjH,disjH,subH,allH,impH,memH,iffH,exH,edgeH,
    negH,child,funcH,nextH,treeEnv,push,params,Evaluation,Child,exists_eq_left]
  apply and_congr_right
  intro _
  apply forall_congr'
  intro i
  apply forall_congr'
  intro _
  apply iff_congr Iff.rfl
  apply or_congr_left
  apply and_congr_right
  intro hi
  constructor
  · rintro ⟨y,hy,h⟩
    exact (val hg hy).2 ▸ h
  exact fun h => ⟨_,hg.2 i hi,h⟩

def borelClause :=
  let realizes := Formula.all (.imp (func 0 7 7)
    (ex (conj evaluationClause (iffP (.mem 9 0) (.mem 1 7)))))
  Formula.all (.imp (reals 0 1) (ex (ex (ex (ex (ex (conj syntaxClause realizes)))))))

theorem borelH (M : Sets.{u}) [Z : ZF M] :
    Formula.holds M.mem (params M) borelClause ↔
      ∀ a, (∀ x, M.mem x a → Baire M x) → InfinityBorel M a := by
  simp only [borelClause,allH,impH,reals,funcH,exH,conjH,iffH,memH,
    params,push,InfinityBorel,Baire]
  apply forall_congr'
  intro a
  apply forall_congr'
  intro _
  apply exists_congr
  intro d
  apply exists_congr
  intro t
  apply exists_congr
  intro l
  apply exists_congr
  intro f
  apply exists_congr
  intro n
  have h := syntaxH a d t l f n
  unfold treeEnv params at h
  rw [h]
  apply and_congr_right
  intro tree
  apply forall_congr'
  intro x
  apply forall_congr'
  intro _
  apply exists_congr
  intro v
  exact and_congr (evaluationH (a := a) (d := d) (t := t) (n := n)
    (x := x) (v := v) tree.2.2.2.2.2.2.2.1) Iff.rfl

def positiveDeterminacy : Formula :=
  conj (gameAD 0) (conj dcClause (conj ordinalClause borelClause))

theorem adPlusH (M : Sets.{u}) [Z : ZF M] :
    Formula.holds M.mem (params M) positiveDeterminacy ↔ ADPlus M := by
  rw [positiveDeterminacy,conjH,conjH,conjH,gameH (params M) 0 rfl,dcH,ordinalH,borelH]
  exact ⟨fun h => ⟨h.1,h.2.1,h.2.2.1,h.2.2.2⟩,fun h => ⟨h.ad,h.dc,h.ordinal,h.borel⟩⟩
end F

theorem evaluationUnique {l n v w : M.obj}
    (tree : SyntaxTree M d t l f n) (hv : Evaluation M d t l f n x v)
    (hw : Evaluation M d t l f n x w) : v = w := by
  obtain ⟨b,hb⟩ := z.separation (neg (iffP (.mem 0 1) (.mem 0 2))) (push v (env w)) t
  have spec (i) : M.mem i b ↔ M.mem i t ∧ ¬ (M.mem i v ↔ M.mem i w) := by
    simp [hb,push,env]
  have localEq (s) (hs : M.mem s t)
      (eq : ∀ i, M.mem i t → Child M d s i → (M.mem i v ↔ M.mem i w)) :
      M.mem s v ↔ M.mem s w := by
    rw [hv.2 _ hs,hw.2 _ hs]
    apply or_congr Iff.rfl
    apply or_congr
    · apply and_congr Iff.rfl
      apply exists_congr
      intro i
      apply and_congr_right
      intro hi
      apply and_congr_right
      intro h
      exact not_congr (eq i hi h)
    apply and_congr Iff.rfl
    apply and_congr Iff.rfl
    apply exists_congr
    intro i
    apply and_congr_right
    intro hi
    apply and_congr_right
    intro h
    exact eq i hi h
  have empty : b = M.empty := by
    apply Classical.byContradiction
    intro ne
    obtain ⟨s,hs,k⟩ := tree.2.2.2.2.1 b (fun _ h => ((spec _).mp h).1) ne
    obtain ⟨ht,hne⟩ := (spec s).mp hs
    exact hne (localEq s ht (fun i hi h =>
      Classical.byContradiction (fun bad => k i ((spec i).mpr ⟨hi,bad⟩) h)))
  apply z.ext
  intro i
  by_cases hi : M.mem i t
  · exact Classical.byContradiction (fun bad =>
      z.empty_spec _ (empty ▸ (spec i).mpr ⟨hi,bad⟩))
  exact iff_of_false (fun h => hi (hv.1 _ h)) (fun h => hi (hw.1 _ h))

end IU611
