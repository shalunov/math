import B2OwnSliceGrammar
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


theorem shiftClosed.isLimit (c : shiftClosed V i) (o : V.Ordinal i)
    (a : V.mem V.omega i) : ¬ ∃ j, V.mem j i ∧ i = V.succ j := by
  rintro ⟨j,d,g⟩
  obtain ⟨k,u,t⟩ := c.later o a d
  rw [g] at u
  rcases (V.mem_succ _ _).mp u with e|rfl
  · exact no_self_at _ (o.2.1 _ d _ e _ t)
  exact no_self_at _ t

variable (h : Inaccessible V κ) (v : levels V κ H)
local notation "W₁" => rankModel h v

theorem small_mark_limit (q : omegaOneGood V κ) {γ : (W₁).obj} (o : (W₁).Ordinal γ) :
    ∃ i, (W₁).Ordinal i ∧ (¬∃ j, (W₁).mem j i ∧ i = (W₁).succ j) ∧
      (W₁).mem (W₁).omega i ∧ (W₁).mem γ i := by
  have g := ordinal_in_actual_rank h.1.1 v (at_top _ _) ((RankSets.ordinal_iff h v γ).mp o) γ.property
  obtain ⟨k,m,d,a⟩ := q.upper h h.2.1 g
  obtain ⟨i,l,y,c⟩ := q.above h m
  have u := (ord_mem h.1.1 l).1 _ y _ d
  let r : (W₁).obj := ⟨i,v.ordinals h.1.1 (at_top _ _) _ l⟩
  refine ⟨r,(RankSets.ordinal_iff h v r).mpr (ord_mem h.1.1 l),?_,u,
    (ord_mem h.1.1 l).1 _ y _ a⟩
  rintro ⟨j,b,e⟩
  exact c.isLimit (ord_mem h.1.1 l) u ⟨j.val,b,congrArg Subtype.val e⟩

end IU13B2.Dyadic.InternalTree.Loom
