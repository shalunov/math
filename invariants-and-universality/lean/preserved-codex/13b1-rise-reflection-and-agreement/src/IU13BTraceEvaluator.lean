import IU13BTraceUniform
import IU13BCodeFormula

namespace IU13B1.TraceName
open IU16410 IU16410.ZFCModel IU16410.CohenRealization IU11121.Forcing IU11121.Extension
open IU16410.CohenRealization.BinaryNames (childBound)
variable {M : ZFCModel.{0}} {P : IU11121.Forcing.Order M.toSets}
  (L : Presentation P) {G : Set M.obj} (g : Generic P G)
  {A B C D E F H K R S T U W X Y a b c d e f h i j k m n p q r s t u v w x y z : M.obj}
set_option maxHeartbeats 2500000


open IU13B2.Dyadic.Cross IU13B.ModelBT.Wadge IU13B.ModelBT.Wadge.Projective
open IU13B.ModelBT.Wadge.Projective.SyntaxTree

def Evaluator (L : Presentation P) (h t g u U : M.obj) :=
  ∀ {G}, ∀ z : Generic P G, ∀ i j,
    let E := extension L z
    let e := checkInclusion L z
    real E i → real E j →
      (E.atPair (z.name U) i j ↔ Evaluates E E.omega (E.power E.omega) (e.j h) (e.j t)
        (e.j g) (e.j u) i j)

theorem evaluator (h t b u : M.obj) : ∃ U, Evaluator L h t b u U := by
  obtain ⟨φ,f⟩ := SyntaxTree.formula
  obtain ⟨o,c,m⟩ := base_names L
  obtain ⟨Y,k⟩ := powers L c
  obtain ⟨Z,l⟩ := powers L Y
  let v := fun a => (labels_total M L.carrier a).choose
  let w := push o (push c (push (v h) (push (v t) (push (v b) (M.env (v u))))))
  obtain ⟨U,d⟩ := restrict L Z φ w
  refine ⟨U,?_⟩
  intro G z i j E e a y
  let p := E.ordered i j
  refine (d z p).trans (Iff.trans ?_ (read_cell (o := E.omega) (h := e.j h) (t := e.j t)
    (g := e.j b) (u := e.j u) a y))
  apply and_congr
  · rw [l z,k z,(m z).2]
    rfl
  refine (f E (push p (z.name ∘ w))).trans ?_
  change Cell E (z.name o) (z.name c) _ _ _ _ _ ↔ _
  rw [(m z).1,(m z).2]
  rfl

end IU13B1.TraceName
