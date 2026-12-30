import B2BothSigns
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
variable {𝒥₀ : V.obj → Prop} {C₀ O₀ S₀ E₀ W₀ G₀ q₀ g₀ a₄ a₅ a₆ : V.obj}

variable {h k₀ t₄ η₁ η₂ t₅ G₁ : V.obj} {u' v' α' y' : N₀.obj}

variable {ℐ : V.obj → Prop} {Z₂ Z₃ Λ Γ : V.obj}

theorem risingTuple.position (o : V.Ordinal κ) (mw : V.mem m V.omega)
    (h : risingTuple V m κ t₀) (a : V.mem i m) (b : V.mem j m)
    (e : V.mem (V.app t₀ i) (V.app t₀ j)) : V.mem i j := by
  rcases (ord_mem V.omega_ord mw).2.2 _ _ a b with rfl|r|r
  · exact (not_self e).elim
  · exact r
  exact (not_self ((ord_mem o (h.1.2 _ b).1).1 _ e _ (h.2 _ _ b a r))).elim

theorem risingTuple.same_range (o : V.Ordinal κ) (mw : V.mem m V.omega)
    (z' : risingTuple V m κ z) (t' : risingTuple V m κ t₀)
    (hit : ∀ i, V.mem i m → ∃ j, V.mem j m ∧ V.app z i = V.app t₀ j) :
    z = t₀ := by
  have step : ∀ n, V.mem n V.omega → V.sub n m →
      (∀ i, V.mem i n → ∃ j x, V.mem j n ∧ V.atPair z i x ∧ V.atPair t₀ j x) →
      ∀ i x, V.mem i n → V.atPair z i x → V.atPair t₀ i x := by
    refine V.induct (push m (push z (V.env t₀)))
      (fun s => V.sub (s 0) (s 1) →
        (∀ i, V.mem i (s 0) → ∃ j x, V.mem j (s 0) ∧ V.atPair (s 2) i x ∧ V.atPair (s 3) j x) →
        ∀ i x, V.mem i (s 0) → V.atPair (s 2) i x → V.atPair (s 3) i x)
      (by sets16410) (fun _ _ i _ l => (V.laws.empty_spec i l).elim) ?_
    intro n nw ih sub e
    have le : V.sub n m := fun k b => sub _ ((V.mem_succ _ _).mpr (.inl b))
    have ns := (V.mem_succ n n).mpr (.inr rfl)
    obtain ⟨j,x,jh,zh,th⟩ := e _ ns
    have im : ∀ i, V.mem i n → ∃ l y, V.mem l n ∧ V.atPair z i y ∧ V.atPair t₀ l y := by
      intro i g
      obtain ⟨l,y,ls,p,q⟩ := e i ((V.mem_succ _ _).mpr (.inl g))
      have r := z'.2 _ _ (le _ g) (sub _ ns) g
      rw [map_at z'.1 p,map_at z'.1 zh,← map_at t'.1 q,← map_at t'.1 th] at r
      have u := t'.position o mw (sub _ ls) (sub _ jh) r
      refine ⟨l,y,?_,p,q⟩
      rcases (V.mem_succ _ _).mp jh with b|rfl
      · exact (ord_mem V.omega_ord nw).1 _ b _ u
      exact u
    have b := ih le im
    intro i y a p
    rcases (V.mem_succ _ _).mp a with l|rfl
    · exact b i y l p
    rcases (V.mem_succ _ _).mp jh with l|rfl
    · have h := z'.2 _ _ (le _ l) (sub _ ns) l
      rw [map_at z'.1 zh,← map_at t'.1 th,map_at t'.1 (b _ _ l (z'.1.2 _ (le _ l)).2)] at h
      exact (not_self h).elim
    rwa [(map_at z'.1 p).symm,map_at z'.1 zh]
  have b := step m mw (fun _ l => l) (by
    intro i l
    obtain ⟨j,jh,p⟩ := hit _ l
    exact ⟨j,_,jh,(z'.1.2 _ l).2,p.symm ▸ (t'.1.2 _ jh).2⟩)
  apply V.laws.ext
  intro x
  constructor
  · intro l
    obtain ⟨i,u,rfl⟩ := z'.1.1 _ l
    exact b i _ u l
  intro l
  obtain ⟨i,u,rfl⟩ := t'.1.1 _ l
  rw [map_at t'.1 (b _ _ u (z'.1.2 _ u).2)]
  exact (z'.1.2 _ u).2


end IU13B2.Dyadic.InternalTree.Loom
