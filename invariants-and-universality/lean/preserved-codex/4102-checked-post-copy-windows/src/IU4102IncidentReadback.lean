import IU4102PostCopyObservers
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace IU4102.Native
open IU4103 IU4103.Form IU4101
universe u
variable {V : Type u} [Membership V V]


variable {w a L W P A G K M C E Q X B F' R Y O U U' T J J' D D' S S' I H₀ V₀ V₁
  i j k l m n x y z r b d f g h t u v p q c e τ σ s' : V}
variable {π o ρ ρ' c' i' k' l' m' n' θ F₀ Z Z' U₀ U₁ H₁ c₀ c₁ e₀ e₁ p₀ p₁ q₀ q₁ : V}
variable {D₀ D₁ T₀ T₁ m₀ m₁ n₀ n₁ r₀ r₁ b₀ b₁ U₂ U₃ : V}
variable {z₀ i₁ i₂ i₃ N : V}
variable {J₀ J₁ J₂ J₃ I₀ I₁ I₂ S₀ S₁ S₂ D₂ D₃ Y₀ Y₁ Y₂ Y₃ x₀ x₁ x₂ x₃
  y₀ y₁ y₂ y₃ w₀ w₁ w₂ z₁ z₂ z₃ X₀ X₁ X₂ G₀ G₁ G₂ H₂ G₃ a₀ a₁ a₂ f₀ f₁ f₂ f₃
  c₂ c₃ c₄ c₅ p₂ p₃ p₄ p₅ q₂ q₃ q₄ q₅ e₂ e₃ e₄ e₅ g₀ g₁ g₂ u₀ u₁ u₂ t₀ t₁ t₂
  h₀ h₁ h₂ j₀ j₁ j₂ l₀ l₁ l₂ k₀ k₁ k₂ m₂ n₂ b₂ d₀ d₁ d₂ r₂ : V}
variable {priv₀ priv₁ local₀ local₁ local₂ local₃ : Prop}
variable {u₃ s s₀ s₁ s₂ i₀ j₃ a₃ b₃ d₃ V₂ V₃ V₄ G₄ H₃ Z₀ Z₁ Z₂ Z₃ N₀ N₁ N₂ N₃ R₀ R₁ R₂ M₀ M₁ M₂ : V}



theorem Near.copyFits (H : ZF V) (hw : omega w) (num : PairNumbering w I z o)
    (bank : ColumnBank w a I z o e N) (rY : RawAddressData w a Y) (rZ : RawAddressData w a Z)
    (fits : Fits a k x y t d h g Y) (near : Near w I z o N b Y Z)
    (bound : ∀ n j, n ∈ d → IncidentSlot w I z o N x y t n j → j ∈ b)
    (xa : x ∈ a) (xy : succ x y) (tw : t ∈ w) (dw : d ∈ w)
    (lower : x ≠ k → ∃ r, succ r x) : Fits a k x y t d h g Z := by
  obtain ⟨v,tv⟩ := rY.cellAt xa tw
  obtain ⟨u,tu⟩ := rZ.cellAt xa tw
  have sub' := (omegaOrd H hw).1 d dw
  have read (n : V) (nd : n ∈ d) : (ColumnZero x v n ↔ ColumnZero x u n) ∧
      (lim x → ∀ l, val v n l ↔ val u n l) := by
    obtain ⟨j,pos⟩ := bank.position H hw num xa tw (sub' n nd)
    exact near j x t n v u (bound n j nd (.inl pos)) pos tv tu
  have link {D i m v n : V} (rd : RawAddressData w a D) (mv : rel D i m v) :
      LinkBit D i m n ↔ n ∈ v :=
    ⟨fun ⟨x,mx,nx⟩ => rd.cellUnique mx mv ▸ nx,fun nv => ⟨v,mv,nv⟩⟩
  refine ⟨?_,?_,?_⟩
  · intro eq
    subst x
    obtain ⟨r,tr,req⟩ := fits.1 rfl
    cases rY.cellUnique tv tr
    refine ⟨u,tu,fun lk n l nd => (req.1 lk n l nd).trans ((read n nd).2 lk l),
      fun n l nd nl => (read n nd).1.symm.trans (req.2 _ _ nd nl)⟩
  · intro ne n l nd nl
    obtain ⟨r,rx⟩ := lower ne
    have same := (succBit rx u n).symm.trans ((read n nd).1.symm.trans (succBit rx v n))
    exact (link rZ tu).trans (same.trans ((link rY tv).symm.trans (fits.2.1 ne n l nd nl)))
  intro ya n l nd nl
  obtain ⟨j,pos⟩ := bank.position H hw num ya (sub' _ nd) tw
  obtain ⟨p,np⟩ := rY.cellAt ya (sub' _ nd)
  obtain ⟨q,nq⟩ := rZ.cellAt ya (sub' _ nd)
  have cell := (near j y n t p q (bound n j nd (.inr pos)) pos np nq).1
  have same := (succBit xy q t).symm.trans (cell.symm.trans (succBit xy p t))
  exact (link rZ nq).trans (same.trans ((link rY np).symm.trans (fits.2.2 ya n l nd nl)))

end IU4102.Native
