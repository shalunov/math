import B2OwnPathRoster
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


open IU13B1.Large
variable {δ i j m n d e χ κ z r w t₀ I J E : V.obj}
variable {𝓙 : V.obj → Prop} {N₀ : ZFCModel.{0}}
open IU13B.ModelBT.Wadge IU13B.ModelBT.Wadge.Rank.Height IU13B1.NativeProjection
variable {p q r₁ r₂ : V.obj}
variable {j' i' L' E' D' Q' T' U' W' w' H' : V.obj}
open RankSets IU13B1.Large.Emb IU13B1.Large.Emb.BisimTest
variable {ℓ θ u₀ v₀ Z₀ : V.obj}

variable {G : SharpEMDecoder V} {a₀ : actualAlphabet V δ} {A₀ B₀ : V.obj}
variable {ι : Inclusion V N₀} {x' y' n' f' : N₀.obj}
variable {Λ μ ν η Φ Ψ Γ Ω : V.obj}
variable {Δ J₀ K₀ : V.obj}
variable {xx yy PP II JJ RR KK LL ii nn ww kk bb : a₀.ext.obj}
variable {ee oo uu aa : a₀.ext.obj}
variable {rules states : a₀.ext.obj}

variable {π₀ Q₀ s₀ p₁ Y₁ c₁ r₀ : N₀.obj} {Z₁ Z₂ : V.obj}

variable {κ' ℓ' θ' R' Y' Z' F' σ A' : V.obj}

variable {a₁ : localMove V δ W H κ ℓ θ R Y j A} {G₁ W₁ : V.obj}


variable {J₁ U₁ E₁ C₁ R₁ F₁ A₁ L₀ L₁ D₀ D₁ E₀ W₀ R₀ : V.obj}
variable {a₂ : issuedArena G a₀ ξ}

variable {M₁ M₂ J₂ x₁ y₁ X₁ X₂ O₁ O₂ R₂ : V.obj}
variable {s₁ : arenaSetup a₂ D i J K F A f}

variable {s₂ s₃ s₄ : turnState V} {b₂ b₃ b₄ : turnRecord V} {bit : Prop}

variable {a₄ : V.obj → turnState V} {b₅ : V.obj → turnRecord V}

def clockIndex (V : ZFCModel.{0}) (b : V.obj → turnRecord V) (Δ Z H R : V.obj) :=
  V.Map R V.omega V.omega ∧
  (∀ n, V.mem n V.omega → ¬V.mem n Δ → V.app R n = V.app Z n) ∧
  ∀ n, V.mem n V.omega → V.mem n Δ → ∀ j, issuedFrom V H R n j ↔ j = (b n).p

variable (h₅ : turnLine a₂ D i J f x y a₄ b₅) (c₅ : turnCodes V a₄ b₅)
variable (r₅ : roundClock V Δ Z H)
variable (l₅ : ∀ n, V.mem n V.omega → (V.mem n Δ ↔ (b₅ n).l ≠ V.empty))

include h₅ c₅ r₅ l₅ in
theorem turnLine.parents : ∃ R, clockIndex V b₅ Δ Z H R := by
  obtain ⟨M,_,u,e⟩ := c₅.parent
  obtain ⟨R,p⟩ := V.relate V.omega V.omega (push Δ (push Z (push H (V.env M))))
    (fun s => (V.mem (s 0) (s 2) ∧ ∃ i, V.atPair (s 5) (s 0) i ∧ V.atPair (s 4) i (s 1)) ∨
      (¬V.mem (s 0) (s 2) ∧ V.atPair (s 3) (s 0) (s 1))) (by sets16410)
  change V.Rel V.omega V.omega R (fun n j =>
    (V.mem n Δ ∧ ∃ i, V.atPair M n i ∧ V.atPair H i j) ∨ (¬V.mem n Δ ∧ V.atPair Z n j)) at p
  change ∀ n, V.mem n V.omega → V.app M n = (b₅ n).p at e
  have prev (n) (w : V.mem n V.omega) (l : V.mem n Δ) := (h₅.outward w ((l₅ _ w).mp l)).1
  obtain ⟨U,m,r⟩ := select p (by
    intro n w
    by_cases l : V.mem n Δ
    · have t := r₅.mark.2 _ (V.omega_ord.1 _ w _ (prev n w l))
      exact ⟨_,t.1,.inl ⟨l,_,by rw [← show V.app M n = (b₅ n).p from e n w]; exact (u.2 _ w).2,t.2⟩⟩
    exact ⟨_,(r₅.base.2 _ w).1,.inr ⟨l,(r₅.base.2 _ w).2⟩⟩)
  refine ⟨U,m,?_,?_⟩
  · intro n w l
    exact (map_at r₅.base ((r n w).resolve_left (fun z => l z.1)).2).symm
  intro n w l j
  obtain ⟨_,k,a,b⟩ := (r n w).resolve_right (fun z => z.1 l)
  have y := (map_at u a).symm.trans (e _ w)
  rw [y] at b
  have z := (map_at r₅.mark b).symm
  exact ⟨fun g => r₅.unique (V.omega_ord.1 _ w _ g.1) (V.omega_ord.1 _ w _ (prev _ w l))
    (.inr g.2) (.inr z),by rintro rfl;exact ⟨prev _ w l,z⟩⟩

end IU13B2.Dyadic.InternalTree.Loom
