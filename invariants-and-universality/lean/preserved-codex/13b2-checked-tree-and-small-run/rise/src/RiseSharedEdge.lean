import RiseAgree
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

theorem row_under (it : Iteration V P L T D₀) (a₀ : V.mem a V.omegaTwo)
    (p₀ : V.mem p P) (px : V.atPair p a x) (s₀ : V.mem s P) (ps : Bank13B2.Prefix V s a t)
    (l : ∀ i v, V.mem i a → V.atPair p i v → ∃ w, V.atPair s i w ∧ extendsAt V D₀ s i w v) :
    Construction.Row V T a t x := by
  obtain ⟨u,e⟩ := prefix_exists V p a
  have o := ord_mem V.laws.omegaTwo_spec.1.1 a₀
  have b := prefix_condition it p₀ o e
  have k := prefix_condition it s₀ o ps
  have d : V.atPair L s u := by
    apply (it.order _ _ s₀ b).mpr
    intro i w j
    obtain ⟨y,z⟩ := (restrict_pair e _ _).mp j
    exact l _ _ z y
  exact it.strengthen _ _ _ _ a₀ b k (prefix_early e) (prefix_early ps)
    (compress it a₀ s₀ ps b (prefix_early e) d) (last_row it p₀ e px)

theorem shared_edge (sys : System V P L T D₀ φ₀ ψ₀) (c : Charts V θ₀ P L T D₀ Γ)
    (l : Lifts V P L A) (d : BitGuard V θ₀ P L Γ A)
    (m : Reading.Master V P L A r)
    (h : Mirrors V θ₀ P L Γ A B f g β) (a₀ : V.mem a V.omegaTwo)
    (a₁ : V.mem a β) (a₂ : V.mem a B) (e : FixedThrough V P L D₀ f g r a)
    (j : Doubles V f g p q) (p₀ : V.mem p P) (p₁ : V.mem p A) (q₀ : V.mem q P)
    (s₀ : V.mem s P) (sr : V.atPair L s r) (sp : V.atPair L s p)
    (qy : V.atPair q a y) :
    ∃ w, V.atPair s a w ∧ extendsAt V D₀ s a w y := by
  have it := sys.iter
  obtain ⟨x,px⟩ := ((h.2 _ a₁ a₂).2 _ _ j p₀ q₀).2.1 ⟨y,qy⟩
  obtain ⟨w,sw,_⟩ := (it.order _ _ s₀ p₀).mp sp _ _ px
  obtain ⟨t,z⟩ := prefix_exists V s a
  obtain ⟨b,v⟩ := prefix_exists V r a
  have o := ord_mem V.laws.omegaTwo_spec.1.1 a₀
  have ts := prefix_condition it s₀ o z
  have tb := restrict_edge it o m.1 s₀ sr z v
  obtain ⟨Q,E,N,R,k,pr,_,ch,u⟩ := sys.cells _ a₀
  have k₀ := restricted_site sys.base k a₀
  have t₀ := (k₀ _).mpr ⟨ts,prefix_early z⟩
  have tx := row_under it a₀ p₀ px s₀ z (fun i w _ => (it.order _ _ s₀ p₀).mp sp i w)
  have ty := row_under it a₀ q₀ qy s₀ z (e _ _ _ j p₀ q₀ s₀ sr sp)
  have g₀ : Matched V θ₀ P Q L Γ a x y t := by
    intro i z' i₀ z₀ zt
    exact together it c l d m a₀ k₀ h a₁ a₂ e j p₀ p₁ q₀ px qy v z₀
      (it.transitive _ _ _ ((k₀ _).mp z₀).1 ts (prefix_condition it m.1 o v) zt tb) i₀
  have xy := decide_edge c a₀ k₀ g₀ tx ty
  refine ⟨_,sw,.inr ⟨_,z,?_⟩⟩
  rcases last_edge it p₀ s₀ sp z px sw with rfl|wx
  · exact xy
  exact (local_rules sys.secondCode pr u ch).2.2 _ _ _ _ t₀ wx xy

end IU13B2.Dyadic.InternalTree.Rise
