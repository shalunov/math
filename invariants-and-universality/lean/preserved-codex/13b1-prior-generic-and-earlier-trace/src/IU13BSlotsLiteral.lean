import IU13BSlotsRoot

namespace IU13B1.Slots
open IU13B1.Sparse
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2 IU13B1.Reflection IU16410.CohenRealization
open IU13B.ModelBT IU13B.ModelBT.Wadge IU13B.ModelBT.Wadge.Projective IU16410.ZFCModel.Columns13B1
open IU13B2.Dyadic IU13B2.Dyadic.Cross IU13B2.Dyadic.InternalTree IU13B2.Dyadic.InternalTree.Rise
open IU13B2.Dyadic.InternalTree.Construction IU11121.Forcing IU11121.Extension
variable {V : ZFCModel.{0}} {X Y U A B C₀ H K S a b f j k χ x y z : V.obj}
variable {E F R L P D Q p q r d t u v n l T : V.obj}
variable {G : Set V.obj} {φ ψ : Formula}
set_option maxHeartbeats 4000000

open IU13B1.TraceName IU13B2.Dyadic.FirstTrace
variable {J I E' : V.obj} {Z : Set V.obj}



open InternalTree.SyntaxAll IU13B1.Tail IU13B.ModelBT.Wadge.Projective.Short
variable {M : ZFCModel.{0}} {w : Stock V} {w' : Stock M}


variable (s : Cross.Stage V P L T D Q R V.empty)
variable (m : Mounted s X Y U H) {Z' : Set V.obj}

variable (g : Generic (internalOrder s.it.orderOn) G) (w₀ : Stock V)


def Literal (V : ZFCModel.{0}) (R Q E : V.obj) :=
  ∀ p x, V.atPair E p x ↔ V.mem p R ∧ ∃ u, V.atPair p V.empty u ∧ interpret V Q u = x

include g m in
theorem write (B₀ : Presentation (tripleOrder w₀)) : ∃ E, Literal V R Q E := by
  obtain ⟨B,tr,i⟩ := ground_transitive_cover V R
  obtain ⟨_,b,mb⟩ := Fragment.Read.evaluate tr Q
  have at_root {r u} (l : V.mem r R) (e : V.atPair r V.empty u) :
      V.app b u = interpret V Q u := by
    have j := (Fragment.components tr (tr _ (tr _ i _ l) _ e)).2
    rw [interpret,←(interprets _ _ _).choose_spec _ _ _ mb j]
  obtain ⟨E,rel⟩ := V.relate R B₀.carrier (push V.empty (V.env b))
    (fun t => ∃ u, V.atPair (t 0) (t 2) u ∧ V.atPair (t 3) u (t 1)) (by int16410)
  refine ⟨E,?_⟩
  intro p x
  constructor
  · intro h
    obtain ⟨_,_,hp,hx,eq⟩ := rel.1 _ h
    obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) eq
    obtain ⟨u,a',e'⟩ := (rel.2 _ _ hp hx).mp h
    exact ⟨hp,u,a',(at_root hp a').symm.trans (map_at mb.map e')⟩
  rintro ⟨hp,u,a',rfl⟩
  have j := (Fragment.components tr (tr _ (tr _ i _ hp) _ a')).2
  have ok := (B₀.valid _).mpr (typed s m g w₀ hp a')
  apply (rel.2 _ _ hp ok).mpr
  exact ⟨u,a',(at_root hp a') ▸ (mb.map.2 _ j).2⟩

end IU13B1.Slots
