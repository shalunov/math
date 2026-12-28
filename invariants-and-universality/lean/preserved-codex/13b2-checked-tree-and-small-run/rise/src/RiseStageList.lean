import RiseStageImage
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

def Lists (V : ZFCModel.{0}) (Y R H o I C₀ a f : V.obj) :=
  ∀ x, V.mem x C₀ →
    (Appeared V Y R H o a x ↔ ∃ i, V.mem i I ∧ V.atPair f i x)

def StageList (V : ZFCModel.{0}) (Y R H L : V.obj) :=
  ∀ a, V.mem a V.omegaTwo →
    V.Map (V.app L a) V.omegaOne (C V) ∧ Lists V Y R H V.omega V.omegaOne (C V) a (V.app L a)

theorem choose_lists (V : ZFCModel.{0}) (Y R H : V.obj)
    (b : ∀ a, V.mem a V.omegaTwo → ∃ B, V.sub B (C V) ∧ V.AtMost B V.omegaOne ∧ (∃ x, V.mem x B) ∧
      ∀ x, Appeared V Y R H V.omega a x ↔ V.mem x B) :
    ∃ L, StageList V Y R H L := by
  obtain ⟨S,k⟩ := V.map_space V.omegaOne (C V)
  obtain ⟨_,d⟩ := V.relate V.omegaTwo S
    (push Y (push R (push H (push V.omega (push V.omegaOne (V.env (C V)))))))
    (fun s => Lists V (s 2) (s 3) (s 4) (s 5) (s 6) (s 7) (s 0) (s 1))
    (by unfold Lists Appeared; int16410)
  change V.Rel V.omegaTwo S _ (Lists V Y R H V.omega V.omegaOne (C V)) at d
  obtain ⟨L,m,l⟩ := select d (by
    intro a i
    obtain ⟨B,s,c,n,z⟩ := b a i
    obtain ⟨f,t,o⟩ := onto_of_small c n
    refine ⟨f,(k _).mpr ⟨t.1,fun _ h => ⟨s _ (t.2 _ h).1,(t.2 _ h).2⟩⟩,?_⟩
    intro x _
    rw [z]
    constructor
    · intro v
      obtain ⟨_,w,rfl⟩ := o _ v
      exact ⟨_,w,(t.2 _ w).2⟩
    rintro ⟨_,j,e⟩
    exact (pair_domain t e).2)
  exact ⟨L,fun _ i => ⟨(k _).mp (m.2 _ i).1,l _ i⟩⟩

theorem final_lists (sys : System V P L T D₀ φ₀ ψ₀) (hc : CH V)
    (M : Presentation (internalOrder sys.iter.orderOn)) (g : Generic (internalOrder sys.iter.orderOn) G)
    (r : CutsAt V P R) (t : V.Product V.omega P Y) :
    let E := extension M g
    let v := checkInclusion M g
    ∃ D, StageList E (v.j (V.power Y)) (v.j R) (filterObj M g) D := by
  intro E v
  apply choose_lists
  intro a i
  have z : v.j V.omegaTwo = E.omegaTwo := full_omega_two sys hc M g
  rw [←z] at i
  obtain ⟨x,b,rfl⟩ := (v.members _ _).mp i
  obtain ⟨Q,c⟩ := cut_exists V P x
  have h := segment_generic sys.iter b c g
  let N := Cross.graph (cut_order sys.iter.orderOn c)
  let K := extension N h
  let u := checkInclusion N h
  obtain ⟨j,k,_⟩ := segment_inclusion M g N h
  have y : j.j K.omegaOne = E.omegaOne :=
    (congrArg j.j (omega_one sys (.inl b) c N h).symm).trans ((k _).trans (full_omega_one sys M g))
  have l := lift_bound j (small_of_equinum (cut_CH sys hc b c N h))
  rw [show j.j (extension N h).omegaOne = E.omegaOne from y] at l
  refine ⟨j.j (C K),?_,l,?_,stage_image sys.iter.orderOn M g r t b c N h j k⟩
  · intro x m
    obtain ⟨_,f,rfl⟩ := (j.members _ _).mp m
    exact old_real j f
  exact ⟨_,(j.mem _ _).mpr ((K.laws.power_spec _ _).mpr (fun _ q => (K.laws.empty_spec _ q).elim))⟩

end IU13B2.Dyadic.InternalTree.Rise
