import B2CompactReentry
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


/-- The assignment starts in the indicated column and survives every
    larger clipping of this same play tape. This set is fixed before
    the response domain is chosen. -/
def enduringTests (V : ZFCModel.{0}) (δ H B T X c P : V.obj) :=
  V.sub P (V.app H δ) ∧ ∀ ν z, V.atPair P ν z ↔
    V.mem (V.ordered ν z) (V.app H δ) ∧ V.mem ν δ ∧ V.Map z V.omega (V.app H ν) ∧
    ∀ μ, V.mem μ δ → V.sub ν μ → typeTrial V V.omega V.empty B T δ X μ c z

theorem enduringTests.make (h : levels V δ H) (B T X c : V.obj) :
    ∃ P, enduringTests V δ H B T X c P := by
  obtain ⟨P,t⟩ := V.cut (V.app H δ)
    (push V.omega (push V.empty (push H (push B (push T (push δ (push X (V.env c))))))))
    (fun s => ∃ ν z A, s 0 = V.ordered ν z ∧ V.mem ν (s 6) ∧ V.atPair (s 3) ν A ∧
      V.Map z (s 1) A ∧ ∀ μ, V.mem μ (s 6) → V.sub ν μ →
        typeTrial V (s 1) (s 2) (s 4) (s 5) (s 6) (s 7) μ (s 8) z)
    (by unfold typeTrial; sets16410)
  change ∀ x, V.mem x P ↔ V.mem x (V.app H δ) ∧
    ∃ ν z A, x = V.ordered ν z ∧ V.mem ν δ ∧ V.atPair H ν A ∧ V.Map z V.omega A ∧
      ∀ μ, V.mem μ δ → V.sub ν μ → typeTrial V V.omega V.empty B T δ X μ c z at t
  obtain ⟨_,m⟩ := h.1
  refine ⟨P,fun _ x => ((t _).mp x).1,?_⟩
  intro ν z
  unfold IU16410.Sets.atPair
  rw [t]
  refine and_congr_right fun _ => ⟨?_,?_⟩
  · rintro ⟨_,_,_,e,d,k,n,g⟩
    obtain ⟨rfl,rfl⟩ := ordered_inj e
    exact ⟨d,(map_at m k).symm ▸ n,g⟩
  rintro ⟨d,n,g⟩
  exact ⟨_,_,_,rfl,d,(m.2 _ (below_top d)).2,n,g⟩

end IU13B2.Dyadic.InternalTree.Loom
