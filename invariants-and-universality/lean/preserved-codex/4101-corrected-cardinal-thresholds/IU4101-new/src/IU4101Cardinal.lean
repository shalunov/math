import IU4101OnDiagrams
set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace IU4101.Charts
open IU4102 IU4102.Native IU4103 IU4103.Form
universe u
variable {V : Type u} [Membership V V]

/-- A concrete failure at the *least* cut. This records the map and
all fiber bounds, as well as the resulting reverse graph. -/
def AtThreshold (w a X D R C E Q F₀ J z o : V) :=
  ∃ b t c Z f, ¬ void b ∧ le b a ∧ Threshold a b t ∧ tail t a c ∧ c ∈ b ∧
    Every Q a b Z ∧ emb (row Q t) (el Z) ∧ graph f (row Q a) (el Z) ∧
    (∀ z', ∃ T : V, ∀ x, x ∈ T ↔ row Q a x ∧ val f x z') ∧
    (∀ z' T, (∀ x, x ∈ T ↔ row Q a x ∧ val f x z') → emb (el T) (row Q c)) ∧
    emb (row Q b) (row Q c) ∧ Obstruction w X D R b C E Q c F₀ J z o

def FamilyFailure (w X D R a : V) :=
  ∃ θ F', ord θ ∧ MapList X R a θ F' ∧ ¬ Common w X D R a θ F'

theorem thresholdAlternatives (H : ZF V) {w a L C E Q X B R D J z o I F₀ : V}
    (hw : omega w) (ha : ord a) (s : Scene w a L C E Q X B R D J z o I F₀)
    (lo : PrefixLower X R Q a) (attain : TailLower X R Q a) (cap : TailUpper X R Q a) :
    Both w X D R a Q ∨ FamilyFailure w X D R a ∨ AtThreshold w a X D R C E Q F₀ J z o := by
  apply Classical.or_iff_not_imp_right.mpr
  intro no
  have sim : Simultaneous w X D R a := by
    intro θ F' o' maps'
    exact Classical.byContradiction fun fail => no (.inl ⟨θ,F',o',maps',fail⟩)
  refine ⟨?_,sim⟩
  intro b pb ba
  refine ⟨thresholdExists H ha (leOrd ha ba) pb,?_⟩
  intro t cut Z
  refine ⟨?_,lowerApplication H hw ha s.space lo attain sim cut⟩
  intro all inc
  obtain ⟨c,tc,cb⟩ := cut.2.1
  obtain ⟨f,g,sets,bound⟩ := upperApplication H ha s.space (lo a (.inr rfl)) cap cut.1 tc inc
  obtain ⟨z',A,_,m,l⟩ := all _ g
  have rev := compose H l (bound z' A m)
  exact no (.inr ⟨b,t,c,Z,f,pb,ba,cut,tc,cb,all,inc,g,sets,bound,rev,
    rawObstruction H hw ha s ba cb rev⟩)

/-- Native ZF+AD result for every original ladder and tower. The
address space and all the target charts are produced before the map,
the target set and the two ranks are chosen. The disjunction is an
obstruction theorem, not a proof of both printed clauses. -/
theorem cardinalThresholdsAlternative (H : ZF V) {w a : V}
    (hw : omega w) (ad : AD w) (ha : ord a) (pa : ¬ void a) (cnt : emb (el a) (el w)) :
    ∃ L C E Q X B R D J z o I F₀, Scene w a L C E Q X B R D J z o I F₀ ∧
      ∀ L₀ C₀ E₀ Q₀, ladder w a L₀ → tower w a L₀ C₀ E₀ Q₀ →
      (Tests Q₀ a ↔ Tests Q a) ∧
      (∀ b c, le b a → c ∈ b → emb (row Q₀ b) (row Q₀ c) →
        Obstruction w X D R b C E Q c F₀ J z o) ∧
      (PrefixLower X R Q a → TailLower X R Q a → TailUpper X R Q a →
        Both w X D R a Q₀ ∨ FamilyFailure w X D R a ∨ AtThreshold w a X D R C E Q F₀ J z o) := by
  obtain ⟨L,C,E,Q,X,B,R,D,J,z,o,I,F₀,s⟩ := sceneExists H hw ad ha pa cnt
  refine ⟨L,C,E,Q,X,B,R,D,J,z,o,I,F₀,s,?_⟩
  intro L₀ C₀ E₀ Q₀ l t
  have same := crossTests H hw ha cnt l t s.space.lad s.space.tw
  refine ⟨same,fun _ _ ba cb rev => rawObstruction H hw ha s ba cb
    (crossReverse H hw ha cnt l t s.space.lad s.space.tw ba cb rev),?_⟩
  intro lo attain cap
  exact (thresholdAlternatives H hw ha s lo attain cap).imp_left
    fun result => ⟨same.mpr result.1,result.2⟩
end IU4101.Charts
