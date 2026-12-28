import RiseResolve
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


theorem resolve_all (sys : System V P L T D₀ φ₀ ψ₀) (q₀ : V.mem q P)
    (z : JointGraph V T D₀ p q r) :
    ∀ a v, V.atPair r a v → Resolved V T D₀ p q r a v := by
  obtain ⟨X,j⟩ := V.cut V.omegaTwo (push T (push D₀ (push p (push q (V.env r)))))
    (fun s => ∃ v, V.atPair (s 5) (s 0) v ∧
      ¬ Resolved V (s 1) (s 2) (s 3) (s 4) (s 5) (s 0) v) (by
      unfold Resolved Bank13B2.Prefix
      repeat first | apply dBoth | apply D.atPair | apply D.atom | apply D.orderedEq
                   | apply D.iff | apply D.every | apply D.both | apply D.some | apply D.neg)
  change ∀ a, V.mem a X ↔ V.mem a V.omegaTwo ∧ ∃ v, V.atPair r a v ∧
    ¬ Resolved V T D₀ p q r a v at j
  intro a v h
  apply Classical.byContradiction
  intro n
  obtain ⟨_,s,_,u⟩ := z.1.2.2
  obtain ⟨i,b,min⟩ := V.laws.foundation _ (nonempty_set
    ((j _).mpr ⟨s _ (u _ ⟨_,h⟩),_,h,n⟩))
  obtain ⟨k,_,y,t⟩ := (j _).mp b
  exact t (resolve_next sys q₀ z k y fun x d _ e => Classical.byContradiction fun l =>
    min x d ((j _).mpr ⟨s _ (u _ ⟨_,e⟩),_,e,l⟩))

theorem common_of_cuts (sys : System V P L T D₀ φ₀ ψ₀)
    (p₀ : V.mem p P) (q₀ : V.mem q P) (u : CompatibleCuts V P L p q) :
    Bank13B2.common V P L p q := by
  obtain ⟨r,z⟩ := joint_graph sys p₀ q₀ u
  have j := resolve_all sys q₀ z
  have r₀ : V.mem r P := by
    refine (sys.iter.conditions _).mpr ⟨z.1,?_⟩
    intro a v h
    obtain ⟨t,pr,e,_⟩ := j _ _ h
    exact ⟨_,_,pr,rfl,e⟩
  have solve (x) (m : V.mem x P) (s : x = p ∨ x = q) : V.atPair L r x := by
    apply (sys.iter.order _ _ r₀ m).mpr
    intro a w h
    obtain ⟨v,b⟩ := (z.2.1 a).mpr (by
      rcases s with rfl|rfl
      · exact .inl ⟨w,h⟩
      exact .inr ⟨w,h⟩)
    obtain ⟨t,pr,_,e,f⟩ := j _ _ b
    have d : BelowSlot V D₀ a t v x := s.elim (fun k => k.symm ▸ e) (fun k => k.symm ▸ f)
    exact ⟨_,b,(d _ h).imp_right fun l => ⟨t,pr,l⟩⟩
  exact ⟨_,r₀,solve _ p₀ (.inl rfl),solve _ q₀ (.inr rfl)⟩

end IU13B2.Dyadic.InternalTree.Rise
