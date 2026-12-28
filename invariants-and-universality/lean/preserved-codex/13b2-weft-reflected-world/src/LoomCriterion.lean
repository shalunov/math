import LoomPrep
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4500000
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU16410.CohenRealization
namespace IU13B2.Dyadic.InternalTree.Loom
open IU11121.Forcing IU11121.Extension FirstTrace StemCode Cross Construction Reading Rise
variable {V E : ZFCModel.{0}} {X Y U A B H K T S a b c f g i j k x y z : V.obj}
variable {F R L P N D Q p q r d s t u v w n m l π τ : V.obj}
variable {W : Stock V} {e : Inclusion V E} {G : Set V.obj}

open SyntaxAll Fragment IU11121.Forcing.Syntax
variable {φ ψ : Formula} {D₀ : V.obj} {O : IU11121.Forcing.Order V.toSets}


variable {I : Set V.obj} {Γ : V.obj} {θ ζ : Formula}

theorem hits_graph (o : OrderOn V P L) (M : Presentation (internalOrder o)) :
    Hits V M.carrier M.edges A G ↔ Hits V P L A G := by
  have b : M.carrier = P := V.laws.ext _ _ fun _ => M.valid _
  have w (D) : DenseOn V M.carrier M.edges D ↔ DenseOn V P L D := by
    rw [b]
    apply and_congr_right
    intro s
    exact forall_congr' fun _ => forall_congr' fun y => exists_congr fun _ =>
      and_congr_right fun x => (M.edge _ _).trans ⟨fun r => r.2.2,fun v => ⟨s _ x,y,v⟩⟩
  exact ⟨fun h _ i t => h _ i ((w _).mpr t),fun h _ i t => h _ i ((w _).mp t)⟩

theorem local_graph (o : OrderOn V P L) (M : Presentation (internalOrder o))
    (z : LocalFilter V M.carrier M.edges A I) : LocalFilter V P L A I := by
  refine ⟨fun x y => ⟨(z.inside x y).1,(M.valid _).mp (z.inside x y).2⟩,z.inhabited,?_,?_,
    (hits_graph o M).mp z.meets⟩
  · intro x i y a b l
    exact z.weak x i y a ((M.valid _).mpr b)
      ((M.edge _ _).mpr ⟨(M.valid _).mp (z.inside x i).2,b,l⟩)
  intro x i y j
  obtain ⟨_,k,v,w⟩ := z.directed _ i _ j
  exact ⟨_,k,((M.edge _ _).mp v).2.2,((M.edge _ _).mp w).2.2⟩

theorem trace_induces (sys : System V P L T D₀ φ ψ)
    (h : Workbook V φ θ P L π k Γ) (c : Encodes θ Printed)
    (r : Rise.Ready V P L A) (d : BitGuard V ζ P L Γ A)
    (g : Generic (internalOrder sys.iter.orderOn) G) {t : V.obj → E.obj}
    (z : Hits V P L A G) (v : Induces V e ζ π Γ P A t G) :
    Induces V e ζ π Γ P A t (Trace V A G) := by
  intro p m n
  refine (and_iff_right n).trans ((v _ m n).trans ?_)
  refine forall_congr' fun a => forall_congr' fun x => imp_congr_right fun yx =>
    exists_congr fun _ => and_congr_left fun _ => and_congr_right fun _ =>
      forall_congr' fun _ => imp_congr_right fun i => iff_congr Iff.rfl ?_
  apply (guarded_hit sys h c r d g z m n yx i).trans
  exact ⟨fun ⟨_,u,l,y⟩ => ⟨_,⟨l,u⟩,y⟩,fun ⟨_,u,y⟩ => ⟨_,u.2,u.1,y⟩⟩

end IU13B2.Dyadic.InternalTree.Loom
