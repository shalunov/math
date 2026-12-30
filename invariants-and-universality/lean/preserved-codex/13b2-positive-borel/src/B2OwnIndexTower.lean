import B2OwnIndexEqual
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


/-- The actual marked level at an uncountable regular cardinal. -/
structure markTower (V : ZFCModel.{0}) (κ B F X : V.obj) : Prop where
  regular : V.Cofinality κ κ
  large : V.mem V.omega κ
  history : relativeHistory V (sharpMarkedDefBase V B) κ F
  top : V.atPair F κ X

theorem markTower.limit (h : markTower V κ B F X) : ¬∃ b, V.mem b κ ∧ κ = V.succ b := by
  rintro ⟨b,_,rfl⟩
  apply rowCard.notSucc _ h.regular.1
  rcases (V.mem_succ _ _).mp h.large with e|e
  · exact h.regular.1.1.2.1 _ (at_top _ _) _ e
  rw [← e]
  exact fun _ z => z

theorem markTower.next (h : markTower V κ B F X) (a : V.mem i κ) : V.mem (V.succ i) κ := by
  have o := h.regular.1.1
  refine (V.ord_compare (ordinal_succ_native (ord_mem o a)) o).resolve_left ?_
  intro z
  exact h.limit ⟨i,a,V.laws.ext _ _ (fun y => ⟨z _,fun b =>
    ((V.mem_succ _ _).mp b).elim (o.1 _ a _) (fun e => e.symm ▸ a)⟩)⟩

theorem markTower.atStage (h : markTower V κ B F X) (a : V.mem i κ) :
    V.atPair F i (V.app F i) := by
  obtain ⟨_,_,rfl,m,_⟩ := h.history
  exact (m.2 _ (below_top a)).2

theorem markTower.stable (h : markTower V κ B F X) (a : V.mem i κ) (q : V.atPair F i Y) :
    relativeLast V (sharpMarkedDefBase V B) i Y := by
  have o := h.regular.1.1
  obtain ⟨Z,G,g,r⟩ := sharp_marked_stage_exists V B i (ord_mem o a)
  obtain rfl := sharp_marked_histories_overlap o (ord_mem o a) h.history g i Y Z q r
  exact ⟨G,g,r⟩

theorem markTower.below (h : markTower V κ B F X) (a : V.mem i κ) (q : V.atPair F i Y) :
    V.sub Y X := sharp_marked_last_monotone (ord_mem h.regular.1.1 a) h.regular.1.1
      (h.stable a q) ⟨F,h.history,h.top⟩ (.inr a)

theorem markTower.find (h : markTower V κ B F X) (a : V.mem x X) :
    ∃ i Y, V.mem i κ ∧ V.atPair F i Y ∧ V.mem x Y :=
  ((h.history.choose_spec.choose_spec.2.2 _ _ h.top).2 h.limit _).mp a

end IU13B2.Dyadic.InternalTree.Loom
