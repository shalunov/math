import RiseSlotImages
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

theorem first_image (A : Stock V) {Z : Set V.obj} (z : Generic (tripleOrder A) Z)
    (w : Visible e F' Z) :
    ∃ F, Visible e F (firstFilter V Z) := by
  let B := pres V
  obtain ⟨F,k⟩ := W'.cut (e.j B.carrier)
    (push (e.j B.carrier) (push (e.j A.Q) (push F' (W'.env (e.j B.edges)))))
    (fun s => ∃ q b, W'.mem q (s 1) ∧ W'.mem b (s 2) ∧ W'.atPair (s 3) q b ∧ W'.atPair (s 4) q (s 0))
    (by int16410)
  change ∀ t, W'.mem t F ↔ W'.mem t (e.j B.carrier) ∧ ∃ q b, W'.mem q (e.j B.carrier) ∧
    W'.mem b (e.j A.Q) ∧ W'.atPair F' q b ∧ W'.atPair (e.j B.edges) q t at k
  have pair (q b) : W'.atPair F' (e.j q) (e.j b) ↔ V.ordered q b ∈ Z := by
    unfold Sets.atPair
    rw [←e.ordered,w]
    exact ⟨fun ⟨_,m,y⟩ => e.inj _ _ y ▸ m,fun h => ⟨_,h,rfl⟩⟩
  refine ⟨F,?_⟩
  intro x
  rw [k,e.members]
  constructor
  · rintro ⟨⟨p,_,rfl⟩,q,b,v,u,h,l⟩
    obtain ⟨q,_,rfl⟩ := (e.members _ _).mp v
    obtain ⟨b,_,rfl⟩ := (e.members _ _).mp u
    exact ⟨p,⟨q,⟨b,(pair _ _).mp h⟩,(B.edge _ _).mp ((e.graph _ _ _).mp l)⟩,rfl⟩
  rintro ⟨p,⟨q,⟨b,h⟩,l⟩,rfl⟩
  exact ⟨⟨p,(B.valid _).mpr l.2.1,rfl⟩,_,_,(e.mem _ _).mpr ((B.valid _).mpr l.1),
    (e.mem _ _).mpr (triple_simple.mp (z.valid _ h)).2.1,(pair _ _).mpr h,
    (e.graph _ _ _).mpr ((B.edge _ _).mpr l)⟩

theorem second_image (A : Stock V) {Z : Set V.obj} (z : Generic (tripleOrder A) Z)
    (w : Visible e F' Z) (j : Inclusion (Ext (factor_first z)) W')
    (k : ∀ x, j.j (ck (factor_first z) x) = e.j x) :
    ∃ H, Visible j H (secondFilter z) := by
  obtain ⟨H,h⟩ := W'.cut (e.j A.Q) (push (e.j (pres V).carrier) (W'.env F'))
    (fun s => ∃ p, W'.mem p (s 1) ∧ W'.atPair (s 2) p (s 0)) (by int16410)
  refine ⟨H,?_⟩
  intro x
  apply (h _).trans
  constructor
  · rintro ⟨m,_,p₀,t⟩
    obtain ⟨a,_,rfl⟩ := (e.members _ _).mp m
    obtain ⟨p,_,rfl⟩ := (e.members _ _).mp p₀
    change W'.mem (W'.ordered (e.j p) (e.j a)) F' at t
    rw [←e.ordered,w] at t
    obtain ⟨b,y,l⟩ := t
    exact ⟨_,⟨p,a,e.inj _ _ l ▸ y,rfl⟩,k _⟩
  rintro ⟨_,⟨p,a,u,rfl⟩,rfl⟩
  change W'.mem (j.j (ck _ a)) (e.j A.Q) ∧ ∃ q, W'.mem q (e.j (pres V).carrier) ∧
    W'.atPair F' q (j.j (ck _ a))
  rw [k]
  have y := triple_simple.mp (z.valid _ u)
  exact ⟨(e.mem _ _).mpr y.2.1,_,(e.mem _ _).mpr (((pres V).valid _).mpr y.1),
    (w _).mpr ⟨_,u,e.ordered _ _⟩⟩

end IU13B2.Dyadic.InternalTree.Rise
