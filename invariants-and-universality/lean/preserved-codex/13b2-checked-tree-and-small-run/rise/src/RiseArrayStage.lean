import RiseCutCH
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

theorem array_stage (sys : System V P L T D₀ φ₀ ψ₀) (hc : CH V)
    (g : Generic (internalOrder sys.iter.orderOn) G) (U : V.obj)
    (club : Bank13B2.Club V C₀) :
    ∃ a Q, V.mem a C₀ ∧ V.Cofinality V.omegaOne a ∧ ∃ c : Cut V P a Q,
      ∃ h : Generic (internalOrder (cut_order sys.iter.orderOn c)) (segment V G Q),
        let W := Cross.graph (cut_order sys.iter.orderOn c)
        let E := extension W h
        let e := checkInclusion W h
        ∃ y, E.Map y E.omegaOne (C E) ∧
          ∀ i, V.mem i V.omegaOne → ∀ n, V.mem n V.omega →
            (E.mem (e.j n) (E.app y (e.j i)) ↔ Bank13B2.read V G U (V.ordered i n)) := by
  obtain ⟨_,k⟩ := V.relate V.omegaTwo (V.singleton U) (V.env U) (fun t => t 1 = t 2) (by int16410)
  obtain ⟨N,m,b⟩ := select k (fun _ _ => ⟨_,(V.laws.pair_spec _ _ _).mpr (.inl rfl),rfl⟩)
  obtain ⟨_,_,_,_,_,_,_,_,f⟩ := internal_transfinite_real_bank sys.iter (chain_bound sys hc) m
  obtain ⟨a,Q,_,i,cf,_,c,_,_,_,r⟩ := f _ club
  have a₂ := club.sub _ i
  have h := segment_generic sys.iter a₂ c g
  let W := Cross.graph (cut_order sys.iter.orderOn c)
  let E := extension W h
  let e := checkInclusion W h
  have p := (r G ((meeting_iff _).mp g)).2.2
  obtain ⟨Z,⟨S,l,y⟩,j⟩ := p E e (filterObj W h)
    (fun q hq => (in_filter W h q).trans ⟨fun w => w.1,fun v => ⟨v,hq⟩⟩)
  obtain ⟨_,z,_⟩ := cf.2.1
  have x := (z.2 _ V.laws.omegaOne_spec.2.1).1
  have u := (l _).mp (y.2 _ ((e.mem _ _).mpr x)).1
  have v : e.j V.omegaOne = E.omegaOne := omega_one sys (.inl a₂) c W h
  rw [v] at u
  refine ⟨a,Q,i,cf,c,h,_,u,?_⟩
  intro t t₀ n n₀
  have eq : V.app N _ = U := b _ (V.laws.omegaTwo_spec.1.1.1 _ a₂ _ x)
  have e' := j _ x _ t₀ _ n₀
  rw [eq] at e'
  exact e'

end IU13B2.Dyadic.InternalTree.Rise
