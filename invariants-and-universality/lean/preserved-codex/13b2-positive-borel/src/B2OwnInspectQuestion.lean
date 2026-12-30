import B2OwnInspectAccess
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


noncomputable def roomQuestion : Formula :=
  sharpFEx (sharpFAnd (Classical.choose (emCrossCommon.orderedEq 0 1 2))
    (sharpRename (push 0 (fun n => n+3)) roomRead))

theorem markedRoom.pair (d : markedRoom V B X s K)
    (x₀ : V.mem x X) (y₀ : V.mem y X) : V.mem (V.ordered x y) X :=
  d.domain.cl.pair _ _ (d.domain.cl.pair _ _ x₀ x₀) (d.domain.cl.pair _ _ x₀ y₀)

theorem markedRoom.question (d : markedRoom V B X s K) (k : V.mem c X)
    (u : V.mem a X) (w : V.mem i X) :
    sharpClassSat V.mem (fun z => V.mem z X) (push c (push a (push i s))) roomQuestion ↔
      roomAnswer V X s i c a := by
  have test (x : V.obj) (h : V.mem x X) :=
    (emCrossCommon.orderedEq 0 1 2).choose_spec V X d.domain.tr
      (push x (push c (push a (push i s)))) (by
        rintro (_|_|_|_|n)
        · exact h
        · exact k
        · exact u
        · exact w
        exact d.domain.slots n)
  have eq (x : V.obj) :
      push x (push c (push a (push i s))) ∘ push 0 (fun n => n+3) = push x (push i s) := by
    funext n
    cases n <;> rfl
  unfold roomQuestion
  simp only [sharp_sat_exist_class,sharp_sat_and_class,sharp_actual_em_rename_sat,eq]
  constructor
  · rintro ⟨x,h,l,r⟩
    have e : x = V.ordered c a := (test x h).mp l
    subst x
    exact r
  intro l
  exact ⟨_,d.pair k u,(test _ (d.pair k u)).mpr rfl,l⟩

end IU13B2.Dyadic.InternalTree.Loom
