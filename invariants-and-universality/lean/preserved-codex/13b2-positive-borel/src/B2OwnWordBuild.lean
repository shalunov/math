import B2OwnWordTape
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


theorem indexTape.extend (p : indexTape V κ V.empty x n z H)
    (nw : V.mem n V.omega) (r : V.mem y κ) (d : V.atPair z n i)
    (m : V.Map z a κ) (g : shiftGraph V i (V.app H n) y f) :
    indexTape V κ V.empty x (V.succ n) z (recordAdd V H (V.succ n) y) := by
  have before (k q) (u : V.mem k (V.succ n)) (v : V.atPair (recordAdd V H (V.succ n) y) k q) :
      V.atPair H k q := (recordAdd.read.mp v).resolve_right
        (fun z => not_self (z.1 ▸ u))
  refine ⟨⟨_,rfl,recordAdd.map p.map r⟩,recordAdd.read.mpr (.inl p.2.1),?_⟩
  rintro t b _ rfl j l v a' u e
  have w := before _ _ b u
  rcases (V.mem_succ _ _).mp b with b|rfl
  · exact p.2.2 _ b _ rfl _ _ _ a' w (before _ _ (natIncrement nw b) e)
  rw [(map_at m a').symm.trans (map_at m d),← map_at p.map w,
    ← map_at (recordAdd.map p.map r) e,recordAdd.last p.map r]
  exact ⟨_,g⟩

theorem markTower.tape (h : markTower V κ B F X) (xk : V.mem x κ) (nw : V.mem n V.omega)
    (m : V.Map z n κ) : ∃ H, indexTape V κ V.empty x n z H := by
  suffices r : ∀ t, V.mem t V.omega → V.sub t n → ∃ H, indexTape V κ V.empty x t z H from
    r _ nw (fun _ v => v)
  refine V.induct (push n (push κ (push V.empty (push x (V.env z))))) (fun s =>
    V.sub (s 0) (s 1) → ∃ H, indexTape V (s 2) (s 3) (s 4) (s 0) (s 5) H)
    (by apply ZFCModel.D.imp; apply ZFCModel.D.sub; apply ZFCModel.D.some; apply indexTape.form)
    ?_ ?_
  · intro _
    have a : V.Map V.empty V.empty κ :=
      ⟨fun _ v => (V.laws.empty_spec _ v).elim,fun _ v => (V.laws.empty_spec _ v).elim⟩
    exact ⟨_,⟨_,rfl,recordAdd.map a xk⟩,recordAdd.read.mpr (.inr ⟨rfl,rfl⟩),
      fun t v => (V.laws.empty_spec t v).elim⟩
  intro t w p s
  change V.sub (V.succ t) n at s
  obtain ⟨H,u⟩ := p (fun _ v => s _ (below_top v))
  change indexTape V κ V.empty x t z H at u
  obtain ⟨l,r⟩ := m.2 _ (s _ (at_top _ _))
  obtain ⟨y,b,o,f,_,g⟩ := h.total l _ (u.map.2 _ (at_top _ _)).1
  exact ⟨_,u.extend w ((h.ord o).mp b) r m g⟩

end IU13B2.Dyadic.InternalTree.Loom
