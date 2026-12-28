import RisePreparation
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

open Cross IU11121.Forcing.Syntax
open Construction
variable {D' : V.obj}
variable {D D₁ J₁ β₀ β₁ B₁ p₁ p₂ q₁ q₂ b₁ b₂ x₁ x₂ y₁ y₂ : V.obj}
variable {h : V.obj}

open Reading
variable {π τ₀ : V.obj} {forms : List Formula}

variable {Γ Γ₀ Γ₁ Ω₀ Ω₁ Φ₀ Φ₁ Δ Ξ : V.obj}

variable {A₁ A₂ F₁ F₂ U₁ U₂ E₁ E₂ T₁ T₂ d₁ d₂ w₁ w₂ : V.obj}

variable {W₀ W₁ W₂ W₃ W₄ W₅ W₆ W₇ Z₀ Z₁ Z₂ Z₃ Z₄ Z₅ : V.obj}

variable {V₁ V₂ D₂ α₁ α₂ σ₀ σ₁ : V.obj}

open BinaryNames
variable {W' : ZFCModel.{0}} {F' : W'.obj} {e : Inclusion V W'}

variable {K' E' : ZFCModel.{0}} {ι' : Inclusion V K'} {ν' : Inclusion V E'} {j' : Inclusion K' E'}

theorem image_slots (s : Cross.Stage V P L T D₀ Q R a)
    (M : Presentation (internalOrder s.it.orderOn)) (g : Generic (internalOrder s.it.orderOn) G)
    (j : Inclusion (s.world g) (extension M g))
    (e : ∀ x, j.j ((s.before g).name x) =
      interpret (extension M g) (j.j (filterObj s.site (s.before g))) ((checkInclusion M g).j x))
    (A : Stock (s.world g)) :
    ∃ Z, Visible j Z (s.active g A) := by
  let K := s.world g
  let E := extension M g
  let v := checkInclusion M g
  let F := j.j (filterObj s.site (s.before g))
  obtain ⟨B⟩ := triple_presentation A
  obtain ⟨H,t,i⟩ := ground_transitive_cover V R
  obtain ⟨_,f,l⟩ := Read.evaluate (trans_image v t) F
  have edge (p x) (w : V.mem p R) (d : V.atPair p a x) :
      E.atPair f (v.j x) (j.j ((s.before g).name x)) := by
    have z := (v.mem _ _).mpr (Fragment.components t (t _ (t _ i _ w) _ d)).2
    have q : E.app f (v.j x) = j.j ((s.before g).name x) :=
      ((interprets E F _).choose_spec _ _ _ l z).trans (e _).symm
    exact q ▸ (l.map.2 _ z).2
  obtain ⟨Z,k⟩ := E.cut (j.j B.carrier)
    (push (v.j R) (push (filterObj M g) (push (v.j a) (push (v.j H) (push f (E.env (j.j B.edges)))))))
    (fun u => ∃ p x y, E.mem p (u 1) ∧ E.mem p (u 2) ∧ E.atPair p (u 3) x ∧
      E.mem x (u 4) ∧ E.atPair (u 5) x y ∧ E.atPair (u 6) y (u 0)) (by int16410)
  change ∀ z, E.mem z Z ↔ E.mem z (j.j B.carrier) ∧ ∃ p x y, E.mem p (v.j R) ∧
    E.mem p (filterObj M g) ∧ E.atPair p (v.j a) x ∧ E.mem x (v.j H) ∧ E.atPair f x y ∧
      E.atPair (j.j B.edges) y z at k
  refine ⟨Z,?_⟩
  intro z
  rw [k,j.members]
  constructor
  · rintro ⟨⟨b,_,rfl⟩,p,x,_,p₀,gp,d,h,m,y⟩
    obtain ⟨p,u,rfl⟩ := (v.members _ _).mp p₀
    obtain ⟨x,r,rfl⟩ := (v.members _ _).mp h
    have b' := (v.graph _ _ _).mp d
    obtain rfl := (map_at l.map (edge _ _ u b')).symm.trans (map_at l.map m)
    exact ⟨b,⟨p,⟨(in_filter M g p).mp gp,u⟩,x,b',(B.edge _ _).mp ((j.graph _ _ _).mp y)⟩,rfl⟩
  rintro ⟨b,⟨p,⟨gp,u⟩,x,d,y⟩,rfl⟩
  exact ⟨⟨_,(B.valid _).mpr y.2.1,rfl⟩,_,_,_,(v.mem _ _).mpr u,(in_filter M g p).mpr gp,
    (v.graph _ _ _).mpr d,(v.mem _ _).mpr (Fragment.components t (t _ (t _ i _ u) _ d)).2,
    edge _ _ u d,(j.graph _ _ _).mpr ((B.edge _ _).mpr y)⟩

end IU13B2.Dyadic.InternalTree.Rise
