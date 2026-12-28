import WeftInverse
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

def CofinalImage (V : ZFCModel.{0}) (A k : V.obj) :=
  ∃ f, V.Map f A k ∧ ∀ x, V.mem x k →
    ∃ i, V.mem i A ∧ (x = V.app f i ∨ V.mem x (V.app f i))

theorem iso_image (e : Inclusion V E) (v : CofinalImage V A k) :
    CofinalImage E (e.j A) (e.j k) := by
  obtain ⟨f,m,l⟩ := v
  refine ⟨_,lift_map e m,?_⟩
  intro x h
  obtain ⟨x,u,rfl⟩ := (e.members _ _).mp h
  obtain ⟨i,w,q⟩ := l _ u
  refine ⟨_,(e.mem _ _).mpr w,?_⟩
  rw [lift_app e m w,e.mem]
  exact q.imp (congrArg e.j) id

theorem iso_cofinal (e : Inclusion V E) (t : Function.Surjective e.j) (v : V.Cofinality A k) :
    E.Cofinality (e.j A) (e.j k) := by
  refine ⟨iso_card e t v.1,iso_image e v.2.1,?_⟩
  intro x u k'
  obtain ⟨r,a,_⟩ := iso_inverse e t
  obtain ⟨x,x₀,rfl⟩ := (e.members _ _).mp u
  have l := iso_image r (A := e.j x) (k := e.j k) k'
  rw [a,a] at l
  exact v.2.2 x x₀ l

theorem iso_forall (t : Function.Surjective e.j) {p : E.obj → Prop} {q : V.obj → Prop}
    (s : ∀ x, p (e.j x) ↔ q x) : (∀ x, p x) ↔ ∀ x, q x := by
  refine ⟨fun h x => (s x).mp (h _),?_⟩
  intro l y
  obtain ⟨x,rfl⟩ := t y
  exact (s _).mpr (l x)

end IU13B2.Dyadic.InternalTree.Loom
