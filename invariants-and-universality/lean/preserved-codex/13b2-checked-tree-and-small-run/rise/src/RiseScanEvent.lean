import RiseEventUnion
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


theorem event_hit (P₀ : V.obj → Prop) (h : ∃ B, ∀ n, V.mem n B ↔ V.mem n V.omega ∧ P₀ n) :
    Event V (fun x => ∃ n, V.mem n x ∧ P₀ n) := by
  obtain ⟨B,b⟩ := h
  obtain ⟨D,v⟩ := V.cut (C V) (V.env B)
    (fun s => ∃ n, V.mem n (s 0) ∧ V.mem n (s 1)) (by int16410)
  change ∀ x, V.mem x D ↔ V.mem x (C V) ∧ ∃ n, V.mem n x ∧ V.mem n B at v
  have op : COpen V D := by
    refine ⟨fun _ m => ((v _).mp m).1,?_⟩
    intro x m
    obtain ⟨_,n,i,j⟩ := (v _).mp m
    exact ⟨_,V.laws.infinity.1.2 _ ((b _).mp j).1,fun _ l t =>
      (v _).mpr ⟨l,n,(t _ (end_mem _ _)).mp i,j⟩⟩
  refine ⟨_,⟨op.1,fun _ y => y.2.1 _ op⟩,?_⟩
  intro x k
  exact (v _).trans ⟨fun ⟨_,n,i,e⟩ => ⟨n,i,((b _).mp e).2⟩,
    fun ⟨n,i,e⟩ => ⟨k,n,i,(b _).mpr ⟨(V.laws.power_spec _ _).mp k _ i,e⟩⟩⟩

theorem event_scan (V : ZFCModel.{0}) (π v i : V.obj) :
    Event V (fun x => Scan V π v (SetOf V x) i) :=
  event_hit (V := V) (fun n => Bit V π v i n)
    (V.cut V.omega (push π (push v (V.env i))) (fun s => Bit V (s 1) (s 2) (s 3) (s 0))
      (by unfold Bit Address; int16410))

theorem event_accept (π r : V.obj) (m : V.mem d (C V)) :
    Event V (fun x => Accept V π d r (SetOf V x)) := by
  obtain ⟨_,h⟩ := V.relate V.omega (C V) (push π (push d (V.env r)))
    (fun s => V.mem (s 0) (s 3) → ∃ n, V.mem n (s 1) ∧ Bit V (s 2) (s 4) (s 0) n)
    (by unfold Bit Address; int16410)
  change V.Rel V.omega (C V) _ (fun i x => V.mem i d → Scan V π r (SetOf V x) i) at h
  exact (event_all h (fun i _ => (constant_event V _).imp (event_scan V π r i))).agree
    fun _ _ => ⟨fun t _ k => t _ ((V.laws.power_spec _ _).mp m _ k) k,fun t _ _ => t _⟩

end IU13B2.Dyadic.InternalTree.Rise
