import B2InsideRestrict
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


theorem chartLists.internalFinite (a : chartLists V X) : innerFinite V X :=
  fun _ w _ m => a.tuple w m

theorem innerEmbedding.finite (e : innerEmbedding V X Y j) (a : chartLists V X)
    (w : V.app j V.omega = V.omega) : innerFinite V Y := by
  have t : relativeTicket V (fun X _ => chartInsert V X) := by
    unfold chartInsert
    repeat' first | apply relativeTicket.each | apply relativeTicket.some |
      apply relativeTicket.iff | apply relativeTicket.either | apply relativeTicket.mem |
      apply relativeTicket.eq
  have y := (e.map.2 _ a.omega).1
  rw [w] at y
  have h : chartInsert V Y := (e.read t (V.env V.omega) (fun _ => a.omega)).mp a.insert
  exact chartFinite (e.ty _ y) (h.pairs e.ty y) (fun _ _ => h.value e.ty)

structure innerGround (V : ZFCModel.{0}) (A : V.obj) : Prop where
  lists : chartLists V A
  select : ∀ φ, innerSelect V A φ
  pairs : fixedPairs V A
  distinguish : fixedSelect V A
  gen : fixedGenerators V A V.empty
  stock : fixedWords V A V.omega
  fields : ∀ b, fixedFields V A b
  tables : innerTables V A
  rules : innerRules V A

theorem innerGround.image (h : Inaccessible V η) (v : levels V η H)
    (e : Elementary V (V.app H η) A j) (b : V.isTrans A) :
    innerGround V A := by
  have a := v.trans h.1.1 (at_top _ _)
  have w := rank_omega_mem h v
  have t := innerEmbedding.ofFull e a b
  exact ⟨(chartBase.rank h v).lists a b e,
    fun φ => (innerSelect.rank h v φ).move e a b w,
    (fixedPairs.rank h v).move e a b w,
    (fixedSelect.rank h v).move e a b w,
    (fixedGenerators.rank h v).move e a b w,
    (fixedWords.rank h v).move e a b w,
    fun y => (fixedFields.rank h v y).move e a b w,
    (innerTables.rank h v).move t w,
    (innerRules.rank v).move t w⟩

end IU13B2.Dyadic.InternalTree.Loom
