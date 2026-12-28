import RiseReal
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3500000
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU16410.CohenRealization
namespace IU13B2.Dyadic.InternalTree.Rise
variable {V : ZFCModel.{0}} {X Y U A B C₀ H K T S a b c f g i j k χ x y z : V.obj}
variable {E F R L P N D₀ Q p q r d s t u v w n m l : V.obj}
variable {W : Stock V} {J B₀ Z : V.obj}
variable {α β γ δ ε ζ η θ ι κ μ ν ξ ο ρ σ τ φ ψ : V.obj}
open IU11121.Forcing IU11121.Extension FirstTrace StemCode
variable {O : IU11121.Forcing.Order V.toSets} {G : Set V.obj}

open SyntaxAll Fragment
variable {φ₀ ψ₀ θ₀ : Formula} {Ω o : V.obj}


def Supplies (V : ZFCModel.{0}) (P Y : V.obj) :=
  ∀ Q, V.sub Q P → ∃ S, V.mem S Y ∧ Count V S ∧ Stems V Q S

theorem supplies (V : ZFCModel.{0}) (P : V.obj) : ∃ Y, Supplies V P Y := by
  let l : GroundRelation V := fun s x y => V.AtMost y (s 0) ∧ Seed V (s 0) x y
  have d : InternallyCodedRelation V l := by
    intro ι x y
    obtain ⟨_,h⟩ := con (cardF y (ι 0)) (seedF (ι 0) x y)
    exact ⟨_,h V⟩
  obtain ⟨Y,g⟩ := ground_internal_witness_bound (ground_transitive_cover V) d
    (V.env V.omega) (V.power P)
  refine ⟨Y,?_⟩
  intro Q h
  obtain ⟨S,c,s⟩ := preload V Q
  exact g _ ((V.laws.power_spec _ _).mpr h) ⟨S,c,s _ (refl S)⟩

theorem include_all (s : V.sub S H) (d : Count V S) :
    Enough V H (fun A => V.mem V.omega A → V.sub S A) := by
  obtain ⟨T,t⟩ := V.cartesian H H
  obtain ⟨f,m⟩ := V.relate T H (V.env S) (fun e => V.mem (e 1) (e 2)) (by int16410)
  change V.Rel T H f (fun _ x => V.mem x S) at m
  refine ⟨f,?_,?_⟩
  · intro x y a b A c
    apply ZFCModel.trans _ d
    apply sub_bound
    intro z i
    obtain ⟨l,h⟩ := (c _).mp i
    exact (m.2 _ _ ((t _).mpr ⟨_,_,a,b,rfl⟩) l).mp h
  intro A sub e k z i
  have l := sub _ k
  exact e.2 _ _ _ k k (s _ i) ((m.2 _ _ ((t _).mpr ⟨_,_,l,l,rfl⟩) (s _ i)).mpr i)

theorem enlarge_seed (u : Stems V P S) (h : V.sub S A) : Stems V P A := by
  obtain ⟨B,K,b,k,w⟩ := u
  refine ⟨_,_,b,k,?_⟩
  intro x i
  obtain ⟨_,m,n⟩ := w _ i
  exact ⟨_,h _ m,n⟩

end IU13B2.Dyadic.InternalTree.Rise
