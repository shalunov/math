import IU13BSlotsLiteral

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


include m in
theorem actual_table [Countable V.obj] (B₀ : Presentation (tripleOrder w₀)) :
    let R₀ := Cross.graph (cut_order s.it.orderOn s.right)
    ∃ E, Literal V R Q E ∧ Table V R R₀.edges B₀.carrier B₀.edges E := by
  intro R₀
  obtain ⟨G,g,_⟩ := generate (internalOrder s.it.orderOn) (p := V.empty) (blank s.it)
  obtain ⟨E,ev⟩ := write s m g w₀ B₀
  have o := Short.Certificate.ordered R₀
  rw [show R₀.carrier = R from graph_carrier _] at o
  refine ⟨E,ev,o,Short.Certificate.ordered B₀,?_,?_,?_,?_⟩
  · intro p x l
    obtain ⟨hp,u,a',rfl⟩ := (ev _ _).mp l
    exact ⟨hp,(B₀.valid _).mpr (typed s m g w₀ hp a')⟩
  · intro p x y i j
    obtain ⟨hp,u,a',rfl⟩ := (ev _ _).mp i
    obtain ⟨_,v,b',rfl⟩ := (ev _ _).mp j
    exact congrArg (interpret V Q) (functional s hp a' b')
  · intro x hx
    obtain ⟨p,u,hp,a',e⟩ := every_slot s m x (show Triple w₀ x from (B₀.valid x).mp hx)
    exact ⟨p,(ev _ _).mpr ⟨hp,u,a',e⟩⟩
  intro p q hp hq
  constructor
  · intro l x hx
    obtain ⟨_,v,qv,rfl⟩ := (ev _ _).mp hx
    obtain ⟨u,pu,k'⟩ := (check_edge s m g w₀ hp hq).mp ((R₀.edge _ _).mp l).2.2 v qv
    exact ⟨_,(ev _ _).mpr ⟨hp,u,pu,rfl⟩,(B₀.edge _ _).mpr k'⟩
  intro j
  refine (R₀.edge _ _).mpr ⟨hp,hq,(check_edge s m g w₀ hp hq).mpr ?_⟩
  intro v qv
  obtain ⟨y,ly,ey⟩ := j _ ((ev _ _).mpr ⟨hq,v,qv,rfl⟩)
  obtain ⟨_,u,pu,rfl⟩ := (ev _ _).mp ly
  exact ⟨u,pu,(B₀.edge _ _).mp ey⟩

end IU13B1.Slots
