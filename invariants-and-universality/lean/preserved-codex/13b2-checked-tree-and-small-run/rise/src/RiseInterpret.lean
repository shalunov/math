import RiseSequences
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

theorem eval_overlap (l : Read.Evaluation V T F R g) (r : Read.Evaluation V S F U f)
    (m : V.mem x T) (n : V.mem x S) : V.app g x = V.app f x := by
  obtain ⟨B,d⟩ := V.cut T (push S (push g (V.env f)))
    (fun s => V.mem (s 0) (s 1) ∧ ∃ y z, V.atPair (s 2) (s 0) y ∧ V.atPair (s 3) (s 0) z ∧ y ≠ z)
    (by int16410)
  change ∀ i, V.mem i B ↔ V.mem i T ∧ V.mem i S ∧ ∃ y z, V.atPair g i y ∧ V.atPair f i z ∧ y ≠ z at d
  have fail (x) (a : V.mem x T) (b : V.mem x S) (h : V.app g x ≠ V.app f x) : V.mem x B :=
    (d _).mpr ⟨a,b,_,_,(l.map.2 _ a).2,(r.map.2 _ b).2,h⟩
  by_contra bad
  obtain ⟨i,i₀,q⟩ := raw_name_minimal l.trans (B := B) (fun _ j => ((d _).mp j).1) ⟨_,fail _ m n bad⟩
  obtain ⟨a,b,_,_,h,k,j⟩ := (d _).mp i₀
  apply j
  rw [←map_at l.map h,←map_at r.map k]
  apply V.laws.ext
  intro v
  rw [l.rule _ a,r.rule _ b]
  apply exists_congr
  intro z
  apply and_congr_right
  intro u
  have e : V.app g z = V.app f z := Classical.byContradiction fun ne =>
    q z (fail z (Read.stays l.trans a u) (Read.stays r.trans b u) ne) (Read.falls u)
  rw [e]

theorem interprets (V : ZFCModel.{0}) (F x : V.obj) :
    ∃ y, ∀ T R g, Read.Evaluation V T F R g → V.mem x T → V.app g x = y := by
  obtain ⟨_,t,m⟩ := ground_transitive_cover V x
  obtain ⟨_,_,l⟩ := Read.evaluate t F
  exact ⟨_,fun _ _ _ h i => eval_overlap h l i m⟩

noncomputable def interpret (V : ZFCModel.{0}) (F x : V.obj) := (interprets V F x).choose

theorem interpret_iff (V : ZFCModel.{0}) (F x v : V.obj) :
    V.mem v (interpret V F x) ↔ ∃ y, Read.Live V F x y ∧ interpret V F y = v := by
  obtain ⟨_,t,m⟩ := ground_transitive_cover V x
  obtain ⟨_,_,l⟩ := Read.evaluate t F
  rw [interpret,←(interprets _ _ _).choose_spec _ _ _ l m,l.rule _ m]
  exact exists_congr fun _ => and_congr_right fun u => by
    rw [(interprets _ _ _).choose_spec _ _ _ l (Read.stays t m u)]
    rfl

end IU13B2.Dyadic.InternalTree.Rise
