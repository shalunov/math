import UniformFormula1634

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000
noncomputable section
namespace IU1634.Internal
open IUActualGroundForcing ZFSet MixedBV.Ground MixedBV.Ground.Relative
universe u
variable {M l : ZFSet.{u}}

macro "uniform_def" U:term:max args:term:max : tactic => `(tactic|
  repeat' first
    | apply Test.inj $U
    | apply Test.func $U
    | apply Test.and
    | apply Test.or
    | apply Test.iff
    | apply Test.not
    | apply Test.imp
    | apply exModel
    | apply allModel
    | apply exMember $U
    | apply allMember $U
    | apply markTest $U
    | apply Test.edge $U
    | apply Test.pairIs $U
    | apply Test.mem
    | apply Test.eq
    | apply subtest $U
    | exact Slot.new
    | exact Slot.new.up
    | exact Slot.new.up.up
    | exact Slot.new.up.up.up
    | exact Slot.new.up.up.up.up
    | exact Slot.new.up.up.up.up.up
    | exact Slot.new.up.up.up.up.up.up
    | exact Slot.new.up.up.up.up.up.up.up
    | exact Slot.new.up.up.up.up.up.up.up.up
    | exact Slot.new.up.up.up.up.up.up.up.up.up
    | exact Slot.new.up.up.up.up.up.up.up.up.up.up
    | exact Slot.new.up.up.up.up.up.up.up.up.up.up.up
    | exact Slot.new.up.up.up.up.up.up.up.up.up.up.up.up
    | exact Slot.new.up.up.up.up.up.up.up.up.up.up.up.up.up
    | exact input
    | exact input.up
    | exact input.up.up
    | exact input.up.up.up
    | exact input.up.up.up.up
    | exact input.up.up.up.up.up
    | exact input.up.up.up.up.up.up
    | exact input.up.up.up.up.up.up.up
    | exact input.up.up.up.up.up.up.up.up
    | exact input.up.up.up.up.up.up.up.up.up
    | exact input.up.up.up.up.up.up.up.up.up.up
    | exact input.up.up.up.up.up.up.up.up.up.up.up
    | exact input.up.up.up.up.up.up.up.up.up.up.up.up
    | exact input.up.up.up.up.up.up.up.up.up.up.up.up.up
    | apply raised
    | exact parameter $args 0
    | exact parameter $args 1
    | exact parameter $args 2
    | exact parameter $args 3
    | exact parameter $args 4
    | exact parameter $args 5
    | exact parameter $args 6
    | exact parameter $args 7
    | exact parameter $args 8
    | exact parameter $args 9
    | exact parameter $args 10
    | exact parameter $args 11
    | exact parameter $args 12)

def RestrictedFactor (N b a E X : ZFSet.{u}) :=
  ∃ f ∈ N, ∃ g ∈ N, IsFunc b b f ∧ IsFunc a b g ∧
    ∀ i ∈ b, ∀ j ∈ a, ∀ u ∈ b, ∀ v ∈ b, pair i u ∈ f → pair j v ∈ g →
      (pair i j ∈ X ↔ pair u v ∈ E)

theorem factor_iff {N b a E X : ZFSet.{u}} :
    RestrictedFactor N b a E X ↔ BinaryRep N b a E X := by
  constructor
  · rintro ⟨f,p,g,q,l,m,h⟩
    exact ⟨f,p,g,q,l,m,fun x i y j u v a b =>
      h _ i _ j _ (pair_mem_prod.mp (l.1 a)).2 _ (pair_mem_prod.mp (m.1 b)).2 a b⟩
  rintro ⟨f,p,g,q,l,m,h⟩
  exact ⟨f,p,g,q,l,m,fun x i y j u _ v _ => h _ i _ j u v⟩

def DiagonalFormula (N : ZFSet.{u}) (w : Nat → ZFSet.{u}) (X : ZFSet.{u}) :=
  X ⊆ w 3 ∧ ¬ RestrictedFactor N (w 1) (w 2) (w 0) X

def diagonal_test {N : ZFSet.{u}} (U : Space N) {w : Nat → ZFSet.{u}} (h : Params N w) :
    Test (root N w) (DiagonalFormula N w) := by
  unfold DiagonalFormula RestrictedFactor
  uniform_def U h

def NameDiagonal {a b c} (P : Plain M a b c) :=
  ∀ σ, GroundName P.full σ → UniformNameFor P.full
    (fun G X => X ⊆ prod b a ∧ ¬ BinaryRep (extension P.full G) b a (val P.full G σ) X)

variable (B : Ground M l) (W : TransitiveZFC M) {a b c t O H τ r : ZFSet.{u}}
    (v : Levels M l a b c t) {P : Plain M a b c} {C : Comparison P O H}
    {A : Continuation C τ r}

include B W v in
theorem plain_name_diagonal (h : PrintedEndings A) : NameDiagonal P := by
  intro σ s
  have xm := basic_name B P.full (B.space.prod v.second.1 v.first.1)
  have n := s.head ((basic_name B P.full v.second.1).head
    ((basic_name B P.full v.first.1).head xm.only))
  apply choose_test B W ((v.steps B).2.2.square B) (plain_size B v P) n
    DiagonalFormula (@diagonal_test)
  · intros; rfl
  · intro G g x _
    simp only [DiagonalFormula,Arguments,push,val_checkName P.full G g.nonempty,factor_iff]
  intro G g
  exact (h.plain G g).2.1 _ (s.mem G)

end IU1634.Internal
