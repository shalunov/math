import B2TraceTypeHigh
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


/-- A single honest argument graph for the issued +3 test. -/
structure futureCell (G : SharpEMDecoder V) (H ν N χ z : V.obj) : Prop where
  domain : V.Map z V.omega (V.app H χ)
  arguments : ∃ J R, rowParams G ν J R z ∧
    (∀ x, V.mem x J ↔ V.Map x V.omega (V.app H ν)) ∧
    ∀ c x, V.mem c G.C → V.mem x J → (V.atPair N c x ↔ V.atPair R c x)

theorem futureCell.make (G : SharpEMDecoder V) (l : Inaccessible V δ)
    (s : levels V δ H) (k : Inaccessible V χ) (d : V.mem χ δ) (u : V.mem ν χ)
    (N : V.obj) : ∃ z, futureCell G H ν N χ z := by
  obtain ⟨W₁,v₁⟩ := s.restrict l.1.1 d
  obtain ⟨J,R,z,m,a,y,t⟩ := (rowLimit.card k.1 v₁ k.2.1).parameters G u N
  rw [← s.agree v₁ l.1.1 (below_top d) (at_top _ _)] at m
  rw [← s.agree v₁ l.1.1 (below_top d) (below_top u)] at y
  exact ⟨z,m,J,R,a,y,t⟩

theorem futureCell.low (h : futureCell G H ν N χ z)
    (l : Inaccessible V δ) (s : levels V δ H)
    (a : Inaccessible V ℓ) (d : V.mem ℓ δ) (b : V.mem χ ℓ) :
    V.mem (V.ordered χ z) (V.app H ℓ) := by
  obtain ⟨W₁,v₁⟩ := s.restrict l.1.1 d
  have m := h.domain
  rw [s.agree v₁ l.1.1 (below_top d) (below_top b)] at m
  rw [s.agree v₁ l.1.1 (below_top d) (at_top _ _)]
  exact rank_limit_closed_ordered v₁ a.1.1 (inaccessible_no_last_rank a)
    (v₁.ordinals a.1.1 (at_top _ _) _ b)
    (rank_map_mem a v₁ (rank_omega_mem a v₁) (column_level v₁ b) m)

end IU13B2.Dyadic.InternalTree.Loom
