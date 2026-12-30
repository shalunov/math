import B2SectionGraphInstall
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


theorem sectionSingle.image (v : innerEmbedding V X Y j) (m : V.mem U X)
    (u : sectionSingle V U) : sectionSingle V (V.app j U) := by
  have h : relativeTicket V (fun _ s => sectionSingle V (s 0)) := by
    refine relativeTicket.congr (C₁ := fun _ s =>
      ∀ x y, V.atPair (s 0) x y → ∀ a z, V.atPair (s 0) a z → x = a → y = z) ?_ ?_
    · repeat' first | apply relativeTicket.eachEdge | apply relativeTicket.imp | apply relativeTicket.eq
    intro _ _
    exact ⟨fun r x y z p q => r x y p x z q rfl, by
      rintro r x y p _ z q rfl
      exact r _ _ _ p q⟩
  exact (v.read h (V.env U) (fun _ => m)).mp u

theorem innerEmbedding.takeValue (v : innerEmbedding V X Y j)
    (m : V.mem U X) (z : V.mem x X) (y₀ : V.mem y X)
    (f : V.atPair (V.app j U) (V.app j x) (V.app j y))
    (r : ∀ t, V.atPair (V.app j U) (V.app j x) t → t = V.app j y) :
    V.atPair U x y ∧ ∀ a b, V.atPair U a b → a = x → b = y := by
  refine ⟨(v.readPair m z y₀).mp f,?_⟩
  rintro _ b p rfl
  have l := (sharp_ambient_ordered_mem_fields v.tx (v.tx _ m _ p)).2
  exact v.inj _ _ l y₀ (r _ ((v.readPair m z l).mpr p))

end IU13B2.Dyadic.InternalTree.Loom
