import B2OwnSlicePadding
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


variable (h : Inaccessible V κ) (v : levels V κ H)
local notation "W₁" => rankModel h v

theorem grammar_at_rank {w : Nat → (W₁).obj} {P K B : (W₁).obj}
    (p : (W₁).Product (W₁).omega (W₁).omega P) (c : sharpEMPaddedCodes W₁ P (w 0))
    (g : SharpEMGrammarAt W₁ B w K) :
    SharpEMGrammarAt V B.val (fun i => (w i).val) K.val := by
  have atom (tag X : (W₁).obj) (hx : (W₁).Rel (w 0) (W₁).omega X (sharpRootRead W₁ tag)) :
      V.Rel (w 0).val V.omega X.val (sharpRootRead V tag.val) :=
    sharp_actual_rank_relation h v (w 0) (W₁).omega X
      (fun a b _ _ => sharp_actual_rank_original_root_read h v tag a b) hx
  have child (tag X : (W₁).obj) (hx : (W₁).Rel (w 0) (w 0) X (sharpChildRead W₁ tag)) :
      V.Rel (w 0).val (w 0).val X.val (sharpChildRead V tag.val) :=
    sharp_actual_rank_relation h v (w 0) (w 0) X
      (fun a b _ _ => sharp_actual_rank_original_child_read h v tag a b) hx
  refine ⟨congrArg Subtype.val g.omega,congrArg Subtype.val g.zero,congrArg Subtype.val g.marked,
    fun n => congrArg Subtype.val (g.tail n),
    sharp_actual_em_padded_roots ((sharp_actual_rank_product h v _ _ _).mp p)
      (padded_stock_rank h v _ _ c),
    atom _ _ g.el,atom _ _ g.er,atom _ _ g.ml,atom _ _ g.mr,atom _ _ g.mk,
    child _ _ g.fl,child _ _ g.fr,child _ _ g.body,(RankSets.map_iff h v _ _ _).mp g.rank,?_⟩
  intro x y a b l
  let x' : (W₁).obj := ⟨x,sharp_actual_rank_member h v (w 0) a⟩
  let y' : (W₁).obj := ⟨y,sharp_actual_rank_member h v (w 0) b⟩
  rw [←rank_apply h v (x := x') g.rank a,←rank_apply h v (x := y') g.rank b]
  exact g.lower x' y' a b l

end IU13B2.Dyadic.InternalTree.Loom
