import WeftSectionTag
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
variable {φ ψ : Formula} {D₀ J Z : V.obj} {I : Set V.obj}
variable {O : IU11121.Forcing.Order V.toSets}
variable {R₀ Q₀ N₀ Y₀ U₀ S₀ : V.obj}
variable {s₀ : Cross.Stage V P L T D₀ Q₀ R₀ V.empty}
variable {B₀ F₀ C₀ : V.obj} {β : Prop}
variable {L' K' U' : V.obj}

def compiled (V : ZFCModel.{0}) (A L K π i g : V.obj) :=
  ∀ x, V.mem x (C V) → atSection V A L K π i x (V.app g x)

theorem section_map (V : ZFCModel.{0}) (A L K π i : V.obj) :
    ∃ B g, V.Map g (C V) B ∧ compiled V A L K π i g := by
  let rel : GroundRelation V := fun s x u =>
    sectionTag V (s 0) (s 1) (s 2) (s 3) (s 4) (s 5) (s 6) (s 7) (s 8) x u
  have d : InternallyCodedRelation V rel :=
    fun q x y => dTag V (q 0) (q 1) (q 2) (q 3) (q 4) (q 5) (q 6) (q 7) (q 8) x y
  let env := push A (push L (push K (push π (push i (push (V.succ A)
    (push V.empty (push V.one (V.env V.omega))))))))
  obtain ⟨B,h⟩ := ground_internal_witness_bound (ground_transitive_cover V) d env (C V)
  obtain ⟨R,r⟩ := V.relate (C V) B env
    (fun s => sectionTag V (s 2) (s 3) (s 4) (s 5) (s 6) (s 7) (s 8) (s 9) (s 10) (s 0) (s 1))
    (dTag V 5 6 7 8 9 10 11 12 13 0 1)
  change V.Rel (C V) B R (rel env) at r
  have total (x) (_ : V.mem x (C V)) : ∃ u, rel env x u := by
    obtain ⟨l,k,b⟩ := fixed_data V A L K π x
    exact ⟨_,section_iff.mpr ⟨l,k,b,rfl⟩⟩
  obtain ⟨g,m,w⟩ := select r (fun x b => h x b (total x b))
  exact ⟨B,g,m,fun x b => section_iff.mp (w x b)⟩

end IU13B2.Dyadic.InternalTree.Loom
