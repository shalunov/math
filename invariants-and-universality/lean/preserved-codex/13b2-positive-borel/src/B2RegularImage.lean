import B2RegularInternal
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



def stageMarked (V : ZFCModel.{0}) (X β r : V.obj) :=
  ∀ x y, V.atPair r x y → V.mem β y ∧ stageRegular V X y

theorem stageMarked.shift (u : stageMarked V X β r)
    (e : Elementary V X Y j) (a : V.isTrans X) (b : V.isTrans Y)
    (m : V.mem β X) (g₀ : V.mem r X) : stageMarked V Y (V.app j β) (V.app j r) := by
  have p : relativeTicket V (fun X s => stageMarked V X (s 0) (s 1)) := by
    unfold stageMarked
    apply relativeTicket.eachEdge
    exact relativeTicket.both (relativeTicket.mem _ _ _) (stageRegular.ticket _ _)
  exact ((innerEmbedding.ofFull e a b).read p (push β (V.env r))
    (by rintro (_|_); exact m; exact g₀)).mp u

theorem fixedMeasure.mark (u : fixedMeasure V X D Z θ r)
    (h : Inaccessible V κ) (v : levels V κ H) (a : X = V.app H κ) (b : V.mem β κ) :
    ∃ χ m, fixedMeasure V X D Z χ m ∧ stageMarked V X β m := by
  subst X
  obtain ⟨χ,m,s',e⟩ := u.regularize h v b
  refine ⟨_,_,s',fun x y t => ?_⟩
  have z := e _ (pair_domain s'.rank t).1
  rw [map_at s'.rank t] at z
  exact ⟨z.1,stageRegular.ofRegular z.2 _⟩


end IU13B2.Dyadic.InternalTree.Loom
