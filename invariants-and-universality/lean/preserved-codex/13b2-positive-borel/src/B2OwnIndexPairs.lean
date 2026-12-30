import B2OwnIndexRows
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


theorem markTower.pair (h : markTower V κ B F X) (a : V.mem x X) (b : V.mem y X) :
    V.mem (V.pair x y) X := by
  obtain ⟨i,U,r,t,u,v⟩ := h.two a b
  obtain ⟨Z,c,d⟩ := h.row r t ((relativeTicket.eq V 0 1).either (relativeTicket.eq V 0 2))
    (push x (fun _ => y)) (by rintro (_|n); exact u; exact v)
  have eq : Z = V.pair x y := by
    apply V.laws.ext
    intro z
    rw [d,V.laws.pair_spec]
    exact ⟨And.right,fun e => ⟨e.elim (fun f => f.symm ▸ u) (fun f => f.symm ▸ v),e⟩⟩
  rwa [← eq]

theorem markTower.ordered (h : markTower V κ B F X) (a : V.mem x X) (b : V.mem y X) :
    V.mem (V.ordered x y) X := h.pair (h.pair a a) (h.pair a b)

theorem markTower.ord (h : markTower V κ B F X) (a : V.Ordinal i) :
    V.mem i X ↔ V.mem i κ := sharp_marked_stage_ordinals h.regular.1.1 h.history _ h.top _ a

theorem markTower.trans (h : markTower V κ B F X) : V.isTrans X :=
  sharp_marked_stage_transitive h.regular.1.1 ⟨F,h.history,h.top⟩

theorem markTower.ordIn (h : markTower V κ B F X) (a : V.mem i κ) : V.mem i X :=
  (h.ord (ord_mem h.regular.1.1 a)).mpr a

theorem markTower.bound (h : markTower V κ B F X) (a : V.mem i κ) (m : V.Map f i κ) :
    ∃ j, V.mem j κ ∧ ∀ t, V.mem t i → V.mem (V.app f t) j := by
  by_contra bad
  apply h.regular.2.2 _ a
  refine ⟨f,m,?_⟩
  intro x u
  by_contra no
  apply bad
  refine ⟨x,u,?_⟩
  intro t d
  rcases h.regular.1.1.2.2 _ _ u (m.2 _ d).1 with e|e|e
  · exact (no ⟨t,d,.inl e⟩).elim
  · exact (no ⟨t,d,.inr e⟩).elim
  exact e

end IU13B2.Dyadic.InternalTree.Loom
