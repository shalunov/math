import B2OwnIndexTower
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


theorem markTower.widen (h : markTower V κ B F X) (a : V.mem i κ) (q : V.atPair F i Y)
    (b : V.mem j κ) (r : V.atPair F j Z) (l : i = j ∨ V.mem i j) :
    V.sub Y Z := sharp_marked_last_monotone (ord_mem h.regular.1.1 a)
      (ord_mem h.regular.1.1 b) (h.stable a q) (h.stable b r) l

theorem markTower.two (h : markTower V κ B F X) (a : V.mem x X) (b : V.mem y X) :
    ∃ i U, V.mem i κ ∧ V.atPair F i U ∧ V.mem x U ∧ V.mem y U := by
  obtain ⟨i,U,r,p,l⟩ := h.find a
  obtain ⟨j,W,t,q,n⟩ := h.find b
  rcases h.regular.1.1.2.2 _ _ r t with v|v|v
  · exact ⟨j,W,t,q,h.widen r p t q (.inl v) _ l,n⟩
  · exact ⟨j,W,t,q,h.widen r p t q (.inr v) _ l,n⟩
  exact ⟨i,U,r,p,l,h.widen t q r p (.inr v) _ n⟩

theorem markTower.row (h : markTower V κ B F X) (a : V.mem i κ) (q : V.atPair F i Y)
    {C : Pred V} (p : relativeTicket V C) (s : Nat → V.obj) (w : ∀ n, V.mem (s n) Y) :
    ∃ Z, V.mem Z X ∧ ∀ x, V.mem x Z ↔ V.mem x Y ∧ C Y (push x s) := by
  obtain ⟨φ,u⟩ := p
  obtain ⟨n,d⟩ := sharp_actual_em_formula_slots V φ
  obtain ⟨g,m,r⟩ := sharp_actual_em_fill_slots n s w
  have y := h.atStage (h.next a)
  have b := (h.history.choose_spec.choose_spec.2.2 _ _ y).1 _ _ (at_top _ _) rfl q
  have st := b.resolve_left (fun t => V.laws.empty_spec _ (t.1 ▸ w 0))
  have tr := sharp_marked_stage_transitive (ord_mem h.regular.1.1 a) (h.stable a q)
  obtain ⟨Z,z,k⟩ := sharp_em_ordinary_def_row st.2 φ m
  refine ⟨Z,h.below (h.next a) y _ z,fun x => (k _).trans (and_congr_right fun j => ?_)⟩
  refine Iff.trans (d _ _ (push x s) ?_) (u _ tr _ (by rintro (_|i); exact j; exact w i))
  rintro (_|i) v
  · rfl
  exact r i (by omega)

end IU13B2.Dyadic.InternalTree.Loom
