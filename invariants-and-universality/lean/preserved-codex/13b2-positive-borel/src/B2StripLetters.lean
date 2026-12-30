import B2DenseSample
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 13000000
open IU16410 IU16410.ZFCModel IU11121.Forcing IU11121.Extension IU13B2.Dyadic.Cross
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {O : IU11121.Forcing.Order V.toSets} {S : Set V.obj}
variable {B x y a b c u v k X Y T f α β γ τ ρ ξ : V.obj}
variable {M : Presentation O} {g : Generic O S}
variable {s t : Nat → V.obj}
open IU16410.ZFCModel.Bank13B2 StemCode Rise
variable {π A U D H L R Q K Z P F N W : V.obj}

variable {i j n d e y₀ y₁ D₀ D₁ J δ : V.obj} {r : Bool}
variable {I E G σ μ ℬ ℛ χ Z₀ Δ : V.obj}
open IU13B1.Large
variable {κ ξ₀ ν₀ Y₀ Z₁ D₂ R₀ J₀ P₀ e₀ : V.obj}
variable {N₀ : ZFCModel.{0}} {ι : Inclusion V N₀} {s₀ : N₀.obj}
variable {m z a₀ b₀ u₀ v₀ w₀ f₀ t₀ r₀ : V.obj}
open SyntaxAll
variable {f₁ f₂ g₁ g₂ n₁ n₂ a₁ a₂ b₁ b₂ m₁ m₂ p₁ p₂ : V.obj}
open IU13B.ModelBT.Wadge IU13B.ModelBT.Wadge.Rank.Height
variable {t₁ t₂ t₃ b₃ a₃ h₀ h₁ h₂ h₃ z₀ z₁ z₂ z₃ e₁ e₂ i₁ i₂ : V.obj}
open IU13B1.NativeProjection
variable {p₀' p₁' w₁ w₂ : V.obj}

variable {W₁ W₂ : ZFCModel.{0}} {η : Inclusion N₀ W₁}
variable {𝒥 : V.obj → Prop}
variable {p₀ : V.obj}
variable {w w' p q r₁ r₂ θ ζ₀ ζ₁ ζ₂ ω ℓ h₄ : V.obj}

structure stripLetters (V : ZFCModel.{0}) (κ γ A D : V.obj) : Prop where
  product : V.Product V.omega κ γ
  flag : ∀ z, V.mem z A ↔ ∃ α, V.mem α κ ∧ z = V.ordered V.one α
  value : V.Map D γ κ
  digit : ∀ n α, V.mem n V.omega → V.mem α κ → V.atPair D (V.ordered n α) α

theorem stripLetters.make (V : ZFCModel.{0}) (κ : V.obj) :
    ∃ γ A D, stripLetters V κ γ A D := by
  obtain ⟨γ,c⟩ := V.cartesian V.omega κ
  obtain ⟨A,f⟩ := V.cut γ (push κ (V.env V.one))
    (fun s => ∃ a, V.mem a (s 1) ∧ s 0 = V.ordered (s 2) a) (by int16410)
  obtain ⟨R,d⟩ := V.relate γ κ (V.env V.omega)
    (fun s => ∃ n, V.mem n (s 2) ∧ s 0 = V.ordered n (s 1)) (by int16410)
  change V.Rel γ κ R (fun z a => ∃ n, V.mem n V.omega ∧ z = V.ordered n a) at d
  obtain ⟨D,m,v⟩ := select d (fun z t => by
    obtain ⟨n,a,b,u,e⟩ := (c _).mp t
    exact ⟨a,u,n,b,e⟩)
  refine ⟨γ,A,D,c,fun z => (f _).trans ⟨And.right,?_⟩,m,?_⟩
  · rintro ⟨α,t,rfl⟩
    exact ⟨(product_entry c _ _).mpr ⟨V.laws.infinity.1.2 _ V.laws.infinity.1.1,t⟩,α,t,rfl⟩
  intro n α p q
  have r := (product_entry c n α).mpr ⟨p,q⟩
  obtain ⟨_,_,e⟩ := v _ r
  have q' := (m.2 _ r).2
  rw [← (ordered_inj (M := V) e).2] at q'
  exact q'

theorem stripLetters.test (l : stripLetters V κ γ A D)
    (_n₀ : V.mem n V.omega) (t : V.mem α κ) : V.mem (V.ordered n α) A ↔ n = V.one := by
  rw [l.flag]
  exact ⟨fun ⟨_,_,w⟩ => (ordered_inj (M := V) w).1,fun u => ⟨α,t,by rw [u]⟩⟩

theorem stripLetters.bank (l : stripLetters V κ γ A D) : letterBank V γ κ A D := by
  have z := V.laws.infinity.1.1
  have o := V.laws.infinity.1.2 _ z
  refine ⟨?_,l.value,?_⟩
  · intro a u
    obtain ⟨_,t,rfl⟩ := (l.flag _).mp u
    exact (product_entry l.product _ _).mpr ⟨o,t⟩
  intro t u P
  by_cases p : P
  · exact ⟨_,(product_entry l.product _ _).mpr ⟨o,u⟩,l.digit _ _ o u,
      (l.test o u).trans ⟨fun _ => p,fun _ => rfl⟩⟩
  have ne : V.empty ≠ V.one := by
    intro h
    have u₀ : V.mem V.empty V.one := (V.mem_succ _ _).mpr (.inr rfl)
    rw [← h] at u₀
    exact not_self u₀
  exact ⟨_,(product_entry l.product _ _).mpr ⟨z,u⟩,l.digit _ _ z u,
    (l.test z u).trans ⟨fun h => (ne h).elim,fun h => (p h).elim⟩⟩

end IU13B2.Dyadic.InternalTree.Loom
