import IU13BSparseTwoWay

namespace IU13B1.Sparse
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2 IU13B1.Reflection IU16410.CohenRealization
open IU13B.ModelBT IU13B.ModelBT.Wadge IU13B.ModelBT.Wadge.Projective IU16410.ZFCModel.Columns13B1
open IU13B2.Dyadic IU13B2.Dyadic.Cross IU13B2.Dyadic.InternalTree IU13B2.Dyadic.InternalTree.Rise
open IU13B2.Dyadic.InternalTree.Construction IU11121.Forcing IU11121.Extension
variable {V : ZFCModel.{0}} {X Y U A B C₀ H K S a b f j k χ x y z : V.obj}
variable {E F R L P D Q p q r d s t u v n m l T : V.obj}
variable {G : Set V.obj} {φ ψ : Formula}
set_option maxHeartbeats 4000000

open IU13B1.TraceName IU13B2.Dyadic.FirstTrace
variable {J I E' : V.obj} {Z : Set V.obj}



open InternalTree.SyntaxAll IU13B1.Tail IU13B.ModelBT.Wadge.Projective.Short
variable {M : ZFCModel.{0}} {w : Stock V} {w' : Stock M}


theorem onto_space (e : Inclusion V M) (o : Function.Surjective e.j) :
    e.j (C V) = C M := by
  apply M.laws.ext
  intro x
  obtain ⟨y,rfl⟩ := o x
  rw [e.mem]
  refine ⟨fun h => real_image e h,fun h => (V.laws.power_spec _ _).mpr ?_⟩
  intro i t
  have l := (M.laws.power_spec _ _).mp h _ ((e.mem _ _).mpr t)
  rw [←e.natural,e.mem] at l
  exact l

theorem onto_step (e : Inclusion V M) (o : Function.Surjective e.j) (w : Stock V)
    (w' : Stock M) (p q : V.obj) :
    Refines (tripleOrder w) p q ↔ Refines (tripleOrder w') (e.j p) (e.j q) := by
  obtain ⟨φ,b⟩ := graphF 0 1 2 3
  let s := push V.omega (push (C V) (push V.empty (V.env (V.ordered p q))))
  have t := (b V s).symm.trans ((onto_holds e o φ s).trans (b M (e.j ∘ s)))
  change Graph V V.omega (C V) V.empty (V.ordered p q) ↔
    Graph M (e.j V.omega) (e.j (C V)) (e.j V.empty) (e.j (V.ordered p q)) at t
  rw [e.natural,onto_space e o,e.zero,e.ordered] at t
  exact (graph_pair w).symm.trans (t.trans (graph_pair w'))

theorem onto_valid (e : Inclusion V M) (o : Function.Surjective e.j) (w : Stock V)
    (w' : Stock M) (p : V.obj) : Triple w p ↔ Triple w' (e.j p) :=
  ⟨triple_up e w',fun h => ((onto_step e o w w' p p).mpr (IU11121.Forcing.self h)).1⟩

end IU13B1.Sparse
