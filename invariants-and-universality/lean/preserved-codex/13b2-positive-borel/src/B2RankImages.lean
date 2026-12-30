import B2GroundSigned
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

theorem rank_subset (ι : Inclusion V N₀) : N₀.sub (ι.j X) (ι.j Y) ↔ V.sub X Y := by
  refine ⟨fun h _ m => (ι.mem _ _).mp (h _ ((ι.mem _ _).mpr m)),?_⟩
  intro h j q
  obtain ⟨i,m,rfl⟩ := (ι.members _ _).mp q
  exact (ι.mem _ _).mpr (h _ m)

theorem rank_nat (ι : Inclusion V N₀) : N₀.mem (ι.j i) N₀.omega ↔ V.mem i V.omega := by
  rw [← ι.natural,ι.mem]

theorem rank_grid (ι : Inclusion V N₀) (d : Grid V π) : Grid N₀ (ι.j π) := by
  obtain ⟨B,p,m,l⟩ := d
  unfold Grid
  rw [← ι.natural]
  exact ⟨_,lift_product ι p,lift_map ι m,lift_inj ι m l⟩

theorem letterBank.image (ι : Inclusion V N₀) (p : letterBank V γ κ A D) :
    letterBank N₀ (ι.j γ) (ι.j κ) (ι.j A) (ι.j D) := by
  refine ⟨(rank_subset ι).mpr p.digits,lift_map ι p.values,?_⟩
  intro t e q
  obtain ⟨a,m,rfl⟩ := (ι.members _ _).mp e
  obtain ⟨z,b,d,r⟩ := p.hit _ m q
  exact ⟨_,(ι.mem _ _).mpr b,(ι.graph _ _ _).mpr d,(ι.mem _ _).trans r⟩

theorem rank_old_map (ι : Inclusion V N₀) {u : N₀.obj}
    (h : V.mem n V.omega) (m : N₀.Map u (ι.j n) (ι.j γ)) :
    ∃ f, V.Map f n γ ∧ ι.j f = u := by
  obtain ⟨B,p⟩ := V.cartesian V.omega γ
  obtain ⟨K,q⟩ := family_exists V B
  have t : N₀.sub u (ι.j B) := by
    intro i s
    obtain ⟨j,a,rfl⟩ := m.1 _ s
    exact (product_entry (lift_product ι p) _ _).mpr
      ⟨(rank_subset ι).mpr (V.omega_ord.1 _ h) _ a,(m.2 _ a).1⟩
  obtain ⟨f,_,rfl⟩ := (ι.members _ _).mp
    (old_family ι q t (finite_map ((rank_nat ι).mpr h) m))
  exact ⟨f,checked_map_return ι m,rfl⟩

end IU13B2.Dyadic.InternalTree.Loom
