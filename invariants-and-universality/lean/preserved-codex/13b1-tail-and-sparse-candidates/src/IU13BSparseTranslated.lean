import IU13BSparseFormula

namespace IU13B1.Sparse
open IU16410 IU16410.ZFCModel IU16410.CohenRealization IU11121.Forcing IU11121.Extension
open IU16410.CohenRealization.BinaryNames (Row dRow raw_name_minimal RawNameDescends)
open IU13B2.Dyadic IU13B2.Dyadic.Fragment IU13B2.Dyadic.InternalTree.Rise
open IU13B.ModelBT.Wadge.Projective IU13B.ModelBT.Wadge.Projective.Short
open IU13B.ModelBT.Wadge.Projective.Short.Certificate
variable {M : ZFCModel.{0}} {P : IU11121.Forcing.Order M.toSets}
  {A B C D E F H K R S T U W X Y a b c d e f h i j k m n p q r s t u v w x y z : M.obj}
set_option maxHeartbeats 3000000

open IU16410.ZFCModel.Bank13B2
variable {N : ZFCModel.{0}} {ι : Inclusion M N} {G : Set M.obj} {I : N.obj}

open Cross InternalTree InternalTree.Reading InternalTree.SyntaxAll
variable (L : Presentation P) {yes : Bool} {θ : Formula}

def Pull (M : ZFCModel.{0}) (C R : M.obj) (G : Set M.obj) : Set M.obj :=
  {c | M.mem c C ∧ ∃ p ∈ G, M.atPair R c p}

def Represents (L : Presentation P) (C R F : M.obj) :=
  ∀ {G}, ∀ g : Generic P G, Visible (checkInclusion L g) (g.name F) (Pull M C R G)

theorem represents (C R : M.obj) : ∃ F, Represents L C R F := by
  obtain ⟨F,u⟩ := TraceName.marked L C R
  refine ⟨F,?_⟩
  intro G g x
  refine (u g x).trans ?_
  exact ⟨fun ⟨c,m,e,h⟩ => ⟨c,⟨m,h⟩,e⟩,fun ⟨c,⟨m,h⟩,e⟩ => ⟨c,m,e,h⟩⟩

def Translation (L : Presentation P) (F x y : M.obj) :=
  ∀ {G}, ∀ g : Generic P G, g.name y =
    interpret (extension L g) (g.name F) (check L g x)

theorem translate (F x : M.obj) : ∃ y, Translation L F x y := by
  obtain ⟨φ,c⟩ := code_value
  obtain ⟨u,h⟩ := labels_total M L.carrier x
  obtain ⟨y,m⟩ := mix L φ F u
  refine ⟨y,?_⟩
  intro G g
  apply SyntaxAll.value L g m
  intro z
  refine (c (extension L g) (g.name ∘ Arg M z F u)).trans ?_
  rw [check_eq L g h]
  rfl

noncomputable def translated (L : Presentation P) (F x : M.obj) := (translate L F x).choose

theorem name_translated (g : Generic P G) (F x : M.obj) :
    g.name (translated L F x) = interpret (extension L g) (g.name F) (check L g x) :=
  (translate L F x).choose_spec g

end IU13B1.Sparse
