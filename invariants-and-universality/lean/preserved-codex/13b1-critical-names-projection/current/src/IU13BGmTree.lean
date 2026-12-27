import IU13BGmWords

/-! The Cantor well-founded-tree test. The word numbering is an actual
bijection in M. Branch quantifiers range over M's whole Baire space. -/
namespace IU13B.ModelBT.Wadge
open IU16410 IU16410.ZFCModel
universe u
variable {M : ZFCModel.{u}}
variable {S H U V i n m x e u v x' e' u' v' : M.obj}
variable {F d W P t A : M.obj}

theorem number_words (M : ZFCModel.{u}) : ∃ F, words M F ∧ M.Equinum F M.omega := by
  obtain ⟨F,w,k⟩ := count_words M
  refine ⟨F,w,antisymm k ?_⟩
  obtain ⟨r,p⟩ := M.relate M.omega F (M.env M.omega)
    (fun s => M.Map (s 1) (s 0) (s 2)) (by sets16410)
  change M.Rel M.omega F r (fun n f => M.Map f n M.omega) at p
  apply disjoint_codes p
  · intro n hn
    obtain ⟨R,t⟩ := M.relate n M.omega (M.env M.omega) (fun s => s 0 = s 0) (by int16410)
    obtain ⟨f,h,_⟩ := select t (fun _ _ => ⟨_,M.laws.infinity.1.1,rfl⟩)
    exact ⟨f,(w _).mpr ⟨n,hn,h⟩,h⟩
  · intro n m f _ _ _ h k
    exact M.laws.ext _ _ fun _ => ⟨fun v => (pair_domain k (h.2 _ v).2).1,
      fun v => (pair_domain h (k.2 _ v).2).1⟩

def valid (M : ZFCModel.{u}) (F d x : M.obj) :=
  ∀ s t i j, M.mem s F → M.mem t F → M.sub s t → M.atPair d s i → M.atPair d t j →
    M.mem j x → M.mem i x

def followsTree (M : ZFCModel.{u}) (w d x b : M.obj) :=
  ∀ n, M.mem n w → ∃ s i, M.Map s n w ∧ M.sub s b ∧ M.atPair d s i ∧ M.mem i x

def branch (M : ZFCModel.{u}) (w d x : M.obj) :=
  ∃ b, M.Map b w w ∧ followsTree M w d x b

def WF (M : ZFCModel.{u}) (F d W : M.obj) :=
  ∀ x, M.mem x W ↔ real M x ∧ valid M F d x ∧ ¬branch M M.omega d x

theorem tree_set (M : ZFCModel.{u}) (F d : M.obj) : ∃ W, WF M F d W := by
  obtain ⟨W,h⟩ := M.cut (M.power M.omega) (push F (push d (M.env M.omega)))
    (fun s => valid M (s 1) (s 2) (s 0) ∧ ¬branch M (s 3) (s 2) (s 0))
    (by unfold valid branch followsTree; sets16410)
  exact ⟨W,h⟩

/-- The two games with source WF have the same matching objectives as
the games with source IF and the target sets interchanged. -/
theorem two_tree_payoffs (z : M.Product (M.power M.omega) (M.power M.omega) P) (A : M.obj) :
    ∃ F d W D' R R', words M F ∧ M.Map d F M.omega ∧ M.InjOn d F ∧ M.Onto d F M.omega ∧
      WF M F d W ∧ complement M P A D' ∧ coded_payoff M P W A R ∧ coded_payoff M P W D' R' := by
  obtain ⟨F,w,d,m,i,o⟩ := number_words M
  obtain ⟨W,s⟩ := tree_set M F d
  obtain ⟨D',R,R',c,r,q⟩ := both_payoffs z W A
  exact ⟨F,d,W,D',R,R',w,m,i,o,s,c,r,q⟩

theorem tree_test (s : WF M F d W) (h : real M x) :
    ¬M.mem x W ↔ ¬valid M F d x ∨ branch M M.omega d x := by
  rw [s]
  constructor
  · intro k
    by_cases l : valid M F d x
    · exact .inr (Classical.byContradiction fun b => k ⟨h,l,b⟩)
    · exact .inl l
  · exact fun r p => r.elim (fun u => u p.2.1) (fun b => p.2.2 b)

end IU13B.ModelBT.Wadge
