import WeftSigned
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

def flagged (V : ZFCModel.{0}) (Q₀ R₀ A f : V.obj) (G : Set V.obj) (β : Prop) (u : V.obj) :=
  ∃ x y, V.mem x (C V) ∧ V.mem y (C V) ∧ V.atPair f x u ∧ rootValue V Q₀ R₀ G x y ∧
    (V.atPair A x y ↔ β)

theorem flagged_iff :
    flagged V Q₀ R₀ A f G β u ↔ ∃ p ∈ G, marks V Q₀ R₀ A f β u p := by
  constructor
  · rintro ⟨x,y,i,j,k,⟨p,⟨l,a⟩,v,s,t⟩,b⟩
    exact ⟨p,l,a,x,y,v,i,j,k,s,t,b⟩
  rintro ⟨p,l,a,x,y,v,i,j,k,s,t,b⟩
  exact ⟨x,y,i,j,k,⟨p,⟨l,a⟩,v,s,t⟩,b⟩

theorem signed_name (M : Presentation O) (Q₀ R₀ A f D : V.obj) (β : Prop) :
    ∃ N, ∀ {G : Set V.obj}, ∀ g : Generic O G, ∀ t,
      (extension M g).mem t (g.name N) ↔
        ∃ u, V.mem u D ∧ (checkInclusion M g).j u = t ∧ flagged V Q₀ R₀ A f G β u := by
  obtain ⟨L,k⟩ := marks_graph V Q₀ R₀ A f D M.carrier β
  let rel : GroundRelation V := fun s x u => Checked V (s 0) x u
  have d : InternallyCodedRelation V rel := fun ι i j => dChecked V (ι 0) i j
  obtain ⟨B,b⟩ := ground_internal_witness_bound (ground_transitive_cover V) d (V.env M.carrier) D
  obtain ⟨N,h⟩ := V.relate B M.carrier (push D (push M.carrier (V.env L)))
    (fun s => ∃ u, V.mem u (s 2) ∧ Checked V (s 3) u (s 0) ∧ V.atPair (s 4) u (s 1))
    (by apply ZFCModel.D.some; exact (ZFCModel.D.atom V 0 6).both ((dChecked V 7 0 1).both (ZFCModel.D.atPair V 8 0 2)))
  change V.Rel B M.carrier N (fun z p => ∃ u, V.mem u D ∧ Checked V M.carrier u z ∧ V.atPair L u p) at h
  refine ⟨N,?_⟩
  intro G g t
  apply (g.members _ _).trans
  constructor
  · rintro ⟨z,p,j,a,rfl⟩
    obtain ⟨_,_,v,r,m⟩ := h.1 _ a
    obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) m
    obtain ⟨u,i,c,y⟩ := (h.2 _ _ v r).mp a
    exact ⟨_,i,check_eq M g c,flagged_iff.mpr ⟨p,j,(k.2 _ _ i r).mp y⟩⟩
  rintro ⟨u,i,rfl,a⟩
  obtain ⟨p,j,e⟩ := flagged_iff.mp a
  obtain ⟨z,v,c⟩ := b _ i (labels_total V _ _)
  have r := (M.valid _).mpr (g.valid _ j)
  exact ⟨z,p,j,(h.2 _ _ v r).mpr ⟨_,i,c,(k.2 _ _ i r).mpr e⟩,(check_eq M g c).symm⟩

end IU13B2.Dyadic.InternalTree.Loom
