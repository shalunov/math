import RiseIssue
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

theorem sheet_match (it : Iteration V P L T D₀) (j : V.mem J V.omegaTwo) (k : Cut V P J Q)
    (ma : Reading.Master V P L A r) (l : Lifts V P L A) (u : V.Map g V.omega B)
    (mir : Mirrors V θ₀ P L Γ A B f g (V.succ J)) (jb : V.mem J B)
    (w : FixedThrough V P L D₀ f g r (V.succ J))
    (pr : Bank13B2.Prefix V r J b)
    (sign : ∀ i, V.mem i V.omega → ∃ D, V.mem D A ∧ PickSign V Q L U α i D)
    (x : PaintSign V true Q L U V.omega α f X) (x' : PaintSign V true Q L U V.omega β g X)
    (y : PaintSign V false Q L U V.omega α f Y) (y' : PaintSign V false Q L U V.omega β g Y) :
    ForcesSame V Q L U V.omega α β b := by
  intro n z n₀ z₀ zr
  have o := cut_order it.orderOn k
  obtain ⟨D,d₀,sg⟩ := sign _ n₀
  obtain ⟨t,s,t₀,j₀,s₀,sr,su,st⟩ := master_decision it ma l j k d₀ (signed_dense o sg) pr z₀ zr
  obtain ⟨t₁,bit⟩ := (sg _).mp j₀
  obtain ⟨tp,te⟩ := (k _).mp t₁
  obtain ⟨t',double,tp'⟩ := mir.1 _ t₀ tp
  have te' := ((mir.2 _ (end_mem V J) jb).2 _ _ double tp tp').1 te
  have st' := fixed_cut it w double tp tp' s₀ sr st (fun _ e => (V.mem_succ _ _).mpr (.inl (te' _ e)))
  obtain ⟨s',a⟩ := prefix_exists V s J
  have b' := (k _).mpr ⟨prefix_condition it s₀ (ord_mem V.laws.omegaTwo_spec.1.1 j) a,prefix_early a⟩
  have e := compress it j s₀ a tp te st
  have e' := compress it j s₀ a tp' te' st'
  refine ⟨_,b',compress it j s₀ a ((k _).mp z₀).1 ((k _).mp z₀).2 su,?_⟩
  rcases bit with h|h
  · exact .inl ⟨has_down o b' e h,has_down o b' e' (sheet_transfer true x x' u n₀ double h)⟩
  exact .inr ⟨minus_down o b' t₁ e h,minus_down o b' ((k _).mpr ⟨tp',te'⟩) e'
    (sheet_transfer false y y' u n₀ double h)⟩

end IU13B2.Dyadic.InternalTree.Rise
