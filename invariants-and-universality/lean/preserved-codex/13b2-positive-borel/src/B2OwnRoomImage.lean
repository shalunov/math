import B2OwnRoomLaw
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

theorem arenaSetup.board (s : arenaSetup a₂ D i J K F A f)
    (p : upperPath V D B j δ a₀.H) :
    letterBoard V δ (V.app j (V.app a₀.H δ)) (V.app j a₂.S₁) (V.app j a₂.S₂)
      (V.app j a₂.d) (V.app j a₂.Q) (V.app j a₂.T) (V.app j a₂.E) := by
  let P := V.app a₀.H δ
  have a := a₂.board
  have l := s.data.charts
  have h := p.base l s.plan.positions a.tr a.base
  have n₀ := V.laws.infinity.1.1
  have n₁ := V.laws.infinity.1.2 _ n₀
  have n₂ := V.laws.infinity.1.2 _ n₁
  have z := p.source _ l.omega
  have fix := (actual_selected_omega_fixed p.arrow p.source p.target l.omega).2
  have r := (boardRules.iff a.tr a.base).mpr a
  have e := innerEmbedding.ofFull p.arrow p.source p.target
  let y := V.empty
  let y₁ := V.succ V.empty
  let y₂ := V.succ (V.succ V.empty)
  have h₀ := z _ n₀
  have h₁ := z _ n₁
  have h₂ := z _ n₂
  have q := (e.read (boardRules.ticket V)
    (push P (push a₂.T (push a₂.E (push δ (push y (push y₁ (push y₂ (push a₂.S₁ (push a₂.S₂ (push a₂.d (push a₂.Q (V.env a₂.Q))))))))))))
      (by rintro (_|_|_|_|_|_|_|_|_|_|_|n); exact s.plan.positions; exact s.plan.turns; exact s.plan.edges; exact p.height; exact h₀; exact h₁; exact h₂; exact s.menuFirst; exact s.menuNext; exact s.lengths; exact s.data.reply; exact s.data.reply)).mp r
  change boardRules V (V.app j P) (V.app j a₂.T) (V.app j a₂.E) (V.app j δ)
    (V.app j V.empty) (V.app j (V.succ V.empty)) (V.app j (V.succ (V.succ V.empty)))
    (V.app j a₂.S₁) (V.app j a₂.S₂) (V.app j a₂.d) (V.app j a₂.Q) at q
  rw [p.fixed,fix _ n₀,fix _ n₁,fix _ n₂] at q
  exact (boardRules.iff h.1 h.2).mp q

end IU13B2.Dyadic.InternalTree.Loom
