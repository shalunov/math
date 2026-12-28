import RiseSigma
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

variable {A' : Stock V} {B' : V.Map f (C V) (C V)}


def PartOf (V : ZFCModel.{0}) (o c A H r j B : V.obj) :=
  ∀ x, V.mem x B ↔ V.mem x c ∧ Piece V o c r j x ∧
    ∃ f y, V.atPair H j f ∧ V.atPair f x y ∧ V.atPair A x y

theorem part_cut (V : ZFCModel.{0}) (A H r j : V.obj) :
    ∃ B, V.mem B (V.power (C V)) ∧ PartOf V V.omega (C V) A H r j B := by
  obtain ⟨B,e⟩ := V.cut (C V) (push V.omega (push (C V) (push A (push H (push r (V.env j))))))
    (fun s => Piece V (s 1) (s 2) (s 5) (s 6) (s 0) ∧
      ∃ f y, V.atPair (s 4) (s 6) f ∧ V.atPair f (s 0) y ∧ V.atPair (s 3) (s 0) y)
    (by apply D.both; apply piece_def; int16410)
  exact ⟨B,(V.laws.power_spec _ _).mpr (fun _ h => ((e _).mp h).1),e⟩

theorem trace_parts (V : ZFCModel.{0}) (A H r : V.obj) :
    ∃ F, V.Map F V.omega (V.power (C V)) ∧
      ∀ j, V.mem j V.omega → PartOf V V.omega (C V) A H r j (V.app F j) := by
  obtain ⟨_,h⟩ := V.relate V.omega (V.power (C V))
    (push V.omega (push (C V) (push A (push H (V.env r)))))
    (fun s => PartOf V (s 2) (s 3) (s 4) (s 5) (s 6) (s 0) (s 1)) (by
      unfold PartOf
      repeat first | apply piece_def | apply D.every | apply D.iff | apply D.both
                   | apply D.some | apply D.atPair | apply D.atom)
  exact select h (fun _ _ => part_cut V A H r _)

theorem part_iff (c : ContinuousCover V r g H) (m : V.mem j V.omega)
    (b : PartOf V V.omega (C V) A H r j B) (x : V.obj) :
    V.mem x B ↔ V.mem x (C V) ∧ Piece V V.omega (C V) r j x ∧
      V.atPair A x (V.app (V.app H j) x) := by
  obtain ⟨_,h⟩ := c.1
  have t := (c.2 _ m).1.1
  refine (b _).trans (and_congr_right fun i => and_congr_right fun _ => ?_)
  constructor
  · rintro ⟨f,y,q,u,v⟩
    obtain rfl := map_at h q
    exact (map_at t u).symm ▸ v
  exact fun k => ⟨_,_,(h.2 _ m).2,(t.2 _ i).2,k⟩

end IU13B2.Dyadic.InternalTree.Rise
