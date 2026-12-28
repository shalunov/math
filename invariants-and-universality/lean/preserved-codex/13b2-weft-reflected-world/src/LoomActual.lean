import LoomOrder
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

open Fragment

theorem order_name (b : NamePool V U) (c : EdgeCut V U) (r : FirstTrace.Roster V U X P)
    (w : Portion V U W.Q Q) (q : V.mem Q U) :
    ∃ M N, V.mem M U ∧ V.mem N U ∧ Checked V P Q M ∧
      ∀ F R v, FilterOver V U P F → Read.Evaluation V U F R v →
      V.app v M = Q ∧ Edges V X Q (V.sUnion F) (V.app v N) := by
  obtain ⟨T,i,h,M,t⟩ := b _ _ r.order q
  have tr := r.model.transitive
  obtain ⟨A,a,p⟩ := r.model.product q q
  obtain ⟨Y,j,l,u,z⟩ := b _ _ r.order a
  obtain ⟨N,n,k⟩ := c _ _ _ _ a r.space r.order j
  refine ⟨M,N,(components tr (tr _ i _ t)).2,n,⟨T,h,t⟩,?_⟩
  intro F R v g e
  have eq (x) : V.mem x (V.app v N) ↔ V.mem x A ∧
      ∃ d, V.mem d F ∧ Edge V V.omega X d x := by
    rw [e.rule _ n]
    constructor
    · rintro ⟨_,⟨_,m,y⟩,rfl⟩
      obtain ⟨_,x,b,r,w'⟩ := (k _ _).mp y
      rw [local_check g e j l r]
      exact ⟨b,_,m,w'⟩
    rintro ⟨u,_,m,x⟩
    obtain ⟨_,v₀,_⟩ := (l _ _ z).1 _ u
    exact ⟨_,⟨_,m,(k _ _).mpr ⟨g.sub _ m,_,u,v₀,x⟩⟩,local_check g e j l v₀⟩
  refine ⟨local_check g e i h t,fun _ d => (p _).mp ((eq _).mp d).1,?_⟩
  intro x y d f
  exact (eq _).trans ((and_iff_right ((product_entry p _ _).mpr ⟨d,f⟩)).trans
    (frozen_comparison r w g d f).symm)

def StageOps (V : ZFCModel.{0}) (U : V.obj) :=
  Closure V U ∧ BitCuts V U ∧ NamePool V U ∧ EdgeCut V U

theorem regular_ops_stage (h : Universe V k d H) (ω : V.mem V.omega H) : StageOps V H :=
  ⟨regular_closure h ω,regular_bits h,regular_pool h,regular_edge h⟩

end IU13B2.Dyadic.InternalTree.Loom
