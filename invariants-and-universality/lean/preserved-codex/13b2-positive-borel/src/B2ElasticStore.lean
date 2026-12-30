import B2ElasticBend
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


theorem bookAhead.store
    (h : bookAhead G a₀ d X τ W A₀ j i L f β P R' c Z₁ U)
    (h₀ : firstBook G a₀ X ξ γ H A j i τ W A₀ B₀ b B K L Q)
    (l : Inaccessible V δ) (hit : V.atPair U μ Y)
    (row : highRow G a₀ d X f τ W A₀ j i L β μ Y)
    (sym : fullSymbol G c) (q₀ : bendSymbol G q) :
    ∃ z, V.Map z V.omega (V.app a₀.H μ) ∧ bendArgs V z c ∧ V.atPair Y q z := by
  obtain ⟨S,D,T,s,bend⟩ := h.bends l hit sym
  obtain ⟨_,tj,fresh⟩ := h₀.book.replyLevel row.late
  obtain ⟨_,_,_,s₀,r,_⟩ := fresh.values h.base l a₀.levelsOk s.height
    (below_top (below_top (at_top _ _))) tj
  obtain ⟨H₁,z₁,rfl⟩ := s.localRank
  obtain ⟨H₂,z₂,rfl⟩ := s₀.localRank
  rw [z₁.agree z₂ s.height (at_top _ _) (at_top _ _)] at bend
  obtain ⟨H₃,z₃⟩ := a₀.levelsOk.restrict l.1.1 row.large
  have a := row.inaccessible l
  obtain ⟨u,m,g⟩ := bendArgs.make (z₃.trans a.1.1 (at_top _ _)) (rank_omega_mem a z₃)
    (z₃.trans a.1.1 (at_top _ _) _ (column_codes G a z₃) _ sym.1)
  rw [← a₀.levelsOk.agree z₃ l.1.1 (below_top row.large) (at_top _ _)] at m
  have e := h.base.rank.1 _ h.base.large _ (l.1.1.1 _ l.2.1 _ V.laws.infinity.1.1)
  obtain ⟨_,fr⟩ := s₀.truth
  exact ⟨u,m,g,(q₀.2 fr (z₂.trans s.height (at_top _ _))
    (s₀.contains _ (h.base.stages.ordinals h.base.rank (at_top _ _) _ e)) r m g).mpr bend⟩

end IU13B2.Dyadic.InternalTree.Loom
