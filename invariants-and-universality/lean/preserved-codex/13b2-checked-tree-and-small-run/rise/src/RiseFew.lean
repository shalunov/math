import RiseJoint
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

theorem no_family (sys : System V P L T D₀ φ₀ ψ₀) (h : CH V)
    (j : V.mem J V.omegaTwo) (k : Cut V P J Q)
    (g : Generic (internalOrder (cut_order sys.iter.orderOn k)) G)
    (inj : ∀ α β, V.mem α V.omegaTwo → V.mem β V.omegaTwo →
      (∀ i, V.mem i V.omega → (Bank13B2.read V G U (V.ordered α i) ↔
        Bank13B2.read V G U (V.ordered β i))) → α = β) : False := by
  obtain ⟨p,p₀,x⟩ := no_collision (cut_order sys.iter.orderOn k) g inj
  obtain ⟨θ,e⟩ := lamp_code
  obtain ⟨Γ,c⟩ := chart_all sys e
  obtain ⟨_,_,H,F,h₀,ω,pH,ΩH,r,d⟩ := prepare_CH sys θ Γ
  obtain ⟨T₁,t⟩ := V.cartesian V.omega V.omega
  obtain ⟨B,b,l⟩ := profile_bound h (next_coord j) θ P L Γ
  obtain ⟨X,y⟩ := V.cartesian (V.power T₁) (V.power T₁)
  obtain ⟨C',z⟩ := V.cartesian B X
  have s := trans (power_mono (V.omega_square t)) (small_of_equinum h)
  obtain ⟨_,m⟩ := V.relate V.omegaTwo C'
    (push P (push L (push Γ (push H (push F (push V.omega (push Q (push U (push J (push T₁ (V.env p)))))))))))
    (fun u => SheetCode V θ (u 2) (u 3) (u 4) (u 5) (u 6) (u 7) (u 8) (u 9) (u 10) (u 11) (u 12) (u 0) (u 1))
    (by apply dSheetCode)
  change V.Rel V.omegaTwo C' _ (fun α K => SheetCode V θ P L Γ H F V.omega Q U J T₁ p α K) at m
  apply smaller V.laws.omegaTwo_spec.1 V.laws.omegaTwo_spec.2.1
  refine trans (disjoint_codes m ?_ ?_) (product_one b (product_one s s y) z)
  · intro α _
    obtain ⟨K,u⟩ := issue_sheet θ Γ L U α h₀ ω (h₀.transitive _ ΩH _ j) pH r t k p₀
    refine ⟨K,?_,u⟩
    obtain ⟨_,_,_,_,_,_,_,_,rfl,rfl,rfl,u,v,⟨_,a,_,_,f,_,n,_,_,w⟩,_⟩ := u
    exact (product_entry z _ _).mpr ⟨l _ _ _ _ a f n w,
      (product_entry y _ _).mpr ⟨(V.laws.power_spec _ _).mpr u,(V.laws.power_spec _ _).mpr v⟩⟩
  intro α β _ i i' _ f g'
  obtain ⟨q,u,v,m'⟩ := joint sys j k c d f g'
  exact Classical.byContradiction fun l => x _ u v ⟨_,_,i,i',l,m'⟩

end IU13B2.Dyadic.InternalTree.Rise
