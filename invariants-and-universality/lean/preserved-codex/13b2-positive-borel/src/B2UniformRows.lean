import B2UniformAlphabet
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

theorem rank_pull_count (M : Presentation O) (g : Generic O S)
    (b : V.Product M.carrier V.omega B)
    (h : (extension M g).AtMost (check M g κ) (extension M g).omega) :
    V.AtMost κ (V.power B) := by
  let ι := checkInclusion M g
  let E := extension M g
  obtain ⟨H,m,l⟩ := h
  rw [← ι.natural] at m
  obtain ⟨_,_,D,r⟩ := IU13B1.MeasureRows.rows M g H κ V.omega
  obtain ⟨f,q,z⟩ := rankRows.make V D κ B
  refine ⟨f,q,?_⟩
  intro i j hi hj eq
  have a := (ι.mem _ _).mpr hi
  have c := (ι.mem _ _).mpr hj
  obtain ⟨w,s⟩ := m.2 _ a
  obtain ⟨u,t,v⟩ := (ι.members _ _).mp w
  have u₀ : E.atPair H (ι.j i) (ι.j u) := v.symm ▸ s
  obtain ⟨p,pG,k⟩ := (r i hi u t).mp u₀
  have pb := (product_entry b _ _).mpr ⟨(M.valid _).mpr (g.valid _ pG),t⟩
  have y := (z i hi _ _ pb).mpr k
  rw [eq] at y
  have v₀ : E.atPair H (ι.j j) (ι.j u) := (r j hj u t).mpr ⟨p,pG,(z j hj _ _ pb).mp y⟩
  exact ι.inj _ _ (l _ _ a c ((map_at m u₀).trans (map_at m v₀).symm))

theorem uniform_rank_height (M : Presentation O) :
    ∃ κ, V.Ordinal κ ∧ V.sub V.omegaOne κ ∧ ∀ {S : Set V.obj} (g : Generic O S),
      (extension M g).sub (extension M g).omegaOne (check M g κ) := by
  obtain ⟨B,b⟩ := V.cartesian M.carrier V.omega
  obtain ⟨κ,o,s,n⟩ := rank_ceiling V B
  refine ⟨κ,o,s,fun {_} g => ?_⟩
  rcases ord_compare (ord_image (checkInclusion M g) o)
      (extension M g).laws.omegaOne_spec.1.1 with t | t
  · exact t
  exact (n (rank_pull_count M g b (below_first_count t))).elim

end IU13B2.Dyadic.InternalTree.Loom
