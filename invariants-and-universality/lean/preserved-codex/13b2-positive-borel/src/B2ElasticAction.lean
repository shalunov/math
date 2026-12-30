import B2ElasticUse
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


variable {g₀ M₀ h₀ Z₃ : V.obj}
variable {r₀' : localMove V δ a₀.H Z κ ℓ θ R M₀ g₀ (V.app a₀.H η)}
variable {t' : localMove V δ a₀.H Z κ ℓ θ R M₀ g₀ (V.app a₀.H σ)}
variable {r' : localMove V δ a₀.H Z κ ℓ θ R M₀ g₀ (V.app a₀.H ρ)}

theorem rootedAction.elasticAt
    (a : rootedAction r₀' D T i')
    (frame : returnFrame a₀ Q m κ μ Y Z θ η ℓ R M₀ g₀ r₀')
    (bank : bookAhead G a₀ d X τ W A₀ j i L f β P R' Z₂ Z₁ U)
    (h : firstBook G a₀ X ξ γ H A j i τ W A₀ B₀ b B K L Q)
    (l : Woodin V δ) (sym : entrySymbol G c)
    (wide : ampleCarrier V δ a₀.H D) (tower : stageTower V D) (hℓ : Inaccessible V ℓ)
    (hd : V.mem δ D) (kd : V.mem K D) (ld : V.mem L D)
    (fc : fullSymbol G Z₂) (kμ : V.mem κ μ) (hit : V.atPair U μ Y)
    (row : highRow G a₀ d X f τ W A₀ j i L β μ Y) :
    ∃ q Z₀, everyOccurrence V T (readKit G) δ (V.app i' K) (V.app i' L) c Z₂ q Z₀ ∧
      V.Map Z₀ V.omega (V.app a₀.H μ) ∧ V.atPair Y q Z₀ := by
  have keep := a.fixesWoodin frame l wide tower hℓ hd
  obtain ⟨_,_,_,_,_,_,_,_,arr,_,_,_,_,cut⟩ := a
  have v := a₀.levelsOk
  have md := r₀'.issuer.kδ
  have k : Inaccessible V κ := r₀'.issue.inaccessible
  obtain ⟨H₁,v₁⟩ := v.restrict l.1.1.1 md
  have e := v.agree v₁ l.1.1.1 (below_top md) (at_top _ _)
  have p₁ := readKit.low G (rowLimit.card k.1 v₁ k.2.1)
  have e₁ := v₁.trans k.1.1 (at_top _ _) _ (column_codes G k v₁) _ sym.1
  have s : V.sub (V.app H₁ κ) D := e ▸ arr.trans _ (wide.contains _ (column_level v md))
  have fix : ∀ x, V.mem x (V.app H₁ κ) → V.app i' x = x := by
    intro x t
    rw [← e] at t
    have ke := stageLevel.root frame.large (v.restrict l.1.1.1 frame.small).choose_spec
      (ord_mem l.1.1.1 md) ((v.agree (v.restrict l.1.1.1 frame.small).choose_spec l.1.1.1
        (below_top frame.small) (at_top _ _)) ▸ frame.mounted.source)
    rw [← cut.restriction _ (v.mono l.1.1.1 (below_top frame.small) ke _ t)]
    exact (r₀'.separateFix frame.small ke _ t).1
  obtain ⟨q,q₀⟩ := bendSymbol.existsCode G
  have c₂ := v₁.trans k.1.1 (at_top _ _) _ (column_codes G k v₁) _ fc.1
  have co := v₁.trans k.1.1 (at_top _ _) _ (column_codes G k v₁) _ q₀.1
  obtain ⟨Z₀,m₀,y,args⟩ := bendArgs.small k v₁ c₂
  have old := h.coversOccurrences l sym fc q₀ args wide.contains arr.trans
  have now := old.shift arr.arrow arr.trans arr.target (fun n => s _ (p₁ n))
    (fun n => fix _ (p₁ n)) hd kd ld (s _ e₁) (s _ c₂) (s _ co) (s _ y)
  rw [keep,fix _ e₁,fix _ c₂,fix _ co,fix _ y] at now
  rw [← e] at m₀
  have table := fixedMapUp (v.mono l.1.1.1 (below_top row.large) kμ) m₀
  exact ⟨q,Z₀,now,table,bank.storeAt h l.1 hit row fc q₀ table args⟩

end IU13B2.Dyadic.InternalTree.Loom
