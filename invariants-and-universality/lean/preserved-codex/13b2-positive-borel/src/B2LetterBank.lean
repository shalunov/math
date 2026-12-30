import B2RawGame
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

/-- Each letter reads a bit and one value in the chosen codomain.
    The decoder is a total internal table, including unused letters. -/
structure letterBank (V : ZFCModel.{0}) (γ κ A D : V.obj) : Prop where
  digits : V.sub A γ
  values : V.Map D γ κ
  hit : ∀ t, V.mem t κ → ∀ p : Prop, ∃ z, V.mem z γ ∧
    V.atPair D z t ∧ (V.mem z A ↔ p)

theorem letterBank.build (p : V.Product V.omega κ X)
    (m : V.Map f X γ) (i : V.InjOn f X) (h : V.mem a κ) :
    ∃ A D, letterBank V γ κ A D := by
  obtain ⟨A,b⟩ := V.cut γ (push f (V.env V.one)) (fun s =>
    ∃ t, Address V (s 1) (s 2) t (s 0)) (by unfold Address; sets16410)
  obtain ⟨_,r⟩ := V.relate γ κ (push f (V.env a)) (fun s =>
    (∃ j, Address V (s 2) j (s 1) (s 0)) ∨
      ((¬ ∃ j t, Address V (s 2) j t (s 0)) ∧ s 1 = s 3))
    (by unfold Address; sets16410)
  change ∀ z, V.mem z A ↔ V.mem z γ ∧ ∃ t, Address V f V.one t z at b
  change V.Rel γ κ _ (fun z u => (∃ j, Address V f j u z) ∨
    ((¬ ∃ j t, Address V f j t z) ∧ u = a)) at r
  obtain ⟨D,g,l⟩ := select r (by
    intro z _
    by_cases q : ∃ j t, Address V f j t z
    · obtain ⟨j,t,c⟩ := q
      exact ⟨_,((product_entry p _ _).mp (pair_domain m (address_iff.mp c)).1).2,.inl ⟨j,c⟩⟩
    exact ⟨a,h,.inr ⟨q,rfl⟩⟩)
  have unique {z j t k u} (x : Address V f j t z) (y : Address V f k u z) :
      j = k ∧ t = u := by
    have v := address_iff.mp x
    have w := address_iff.mp y
    exact ordered_inj (M := V) (i _ _ (pair_domain m v).1 (pair_domain m w).1
      ((map_at m v).trans (map_at m w).symm))
  have reads (j t) (c : V.mem j V.omega) (d : V.mem t κ) :
      ∃ z, V.mem z γ ∧ V.atPair D z t ∧ (V.mem z A ↔ j = V.one) := by
    obtain ⟨w,u⟩ := m.2 _ ((product_entry p _ _).mpr ⟨c,d⟩)
    have k := address_iff.mpr u
    obtain ⟨_,v⟩ := (l _ w).resolve_right fun q => q.1 ⟨_,_,k⟩
    refine ⟨_,w,?_,(b _).trans ⟨fun ⟨_,_,e⟩ => (unique k e).1,?_⟩⟩
    · exact Eq.mp (congrArg (V.atPair D (V.app f (V.ordered j t))) (unique v k).2) (g.2 _ w).2
    rintro rfl
    exact ⟨w,_,k⟩
  refine ⟨A,D,fun _ e => ((b _).mp e).1,g,?_⟩
  intro t d β
  by_cases y : β
  · obtain ⟨_,w,v,b⟩ := reads _ _ (V.laws.infinity.1.2 _ V.laws.infinity.1.1) d
    exact ⟨_,w,v,⟨fun _ => y,fun _ => b.mpr rfl⟩⟩
  obtain ⟨_,w,v,b⟩ := reads _ _ V.laws.infinity.1.1 d
  exact ⟨_,w,v,⟨fun e => (zero_ne_one _ (b.mp e)).elim,fun e => (y e).elim⟩⟩

theorem letterBank.ordinary (V : ZFCModel.{0}) :
    ∃ A D, letterBank V V.omega V.omega A D := by
  obtain ⟨_,_,p,m,i⟩ := grid_exists V
  exact letterBank.build p m i V.laws.infinity.1.1

theorem letterBank.ordinal (h : V.mem a κ) :
    ∃ γ A D, V.Ordinal γ ∧ letterBank V γ κ A D := by
  obtain ⟨X,p⟩ := V.cartesian V.omega κ
  obtain ⟨γ,o,f,m,i,_⟩ := V.laws.choice X
  obtain ⟨A,D,t⟩ := letterBank.build p m i h
  exact ⟨γ,A,D,o,t⟩

end IU13B2.Dyadic.InternalTree.Loom
