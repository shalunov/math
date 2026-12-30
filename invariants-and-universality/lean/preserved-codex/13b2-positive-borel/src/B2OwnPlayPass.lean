import B2OwnPlayWalk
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


variable {D₀ D₁ S₁ S₂ : V.obj}
variable {M₁ M₂ J₁ J₂ T₁ T₂ k₁ k₂ x₁ y₁ z₁ z₂ X₁ X₂ o₀ o₁ o₂ : V.obj}


theorem boardAdvance.output
    (l : V.Map f A G₁) (v : V.Map L Y P)
    (t : ∀ u, V.mem u Y → ∃ b, V.mem b Y ∧ boardAdvance V a o₀ o₁ o₂ f u (V.app L u) b) :
    ∃ D, V.Map D Y Y ∧
      ∀ u, V.mem u Y → boardAdvance V a o₀ o₁ o₂ f u (V.app L u) (V.app D u) := by
  obtain ⟨D,h⟩ := V.relate Y Y (push a (push o₀ (push o₁ (push o₂ (push f (V.env L))))))
    (fun s => ∃ m, V.atPair (s 7) (s 0) m ∧ boardAdvance V (s 2) (s 3) (s 4) (s 5)
      (s 6) (s 0) m (s 1)) (by
        unfold boardAdvance
        simp only [boardPoint.components,recordAdd.components,ne_eq]
        sets16410)
  change V.Rel Y Y D (fun u b => ∃ m, V.atPair L u m ∧ boardAdvance V a o₀ o₁ o₂ f u m b) at h
  have step {u b} (q : V.atPair D u b) : boardAdvance V a o₀ o₁ o₂ f u (V.app L u) b := by
    obtain ⟨_,_,w,e,p⟩ := h.1 _ q
    obtain ⟨rfl,rfl⟩ := ordered_inj p
    obtain ⟨m,d,k⟩ := (h.2 _ _ w e).mp q
    rwa [map_at v d]
  have d : V.Map D Y Y := by
    apply LevyGraph.map
    refine ⟨h.1,?_⟩
    intro x w
    obtain ⟨y,i,j⟩ := t _ w
    exact ⟨_,i,(h.2 _ _ w i).mpr ⟨_,(v.2 _ w).2,j⟩,fun _ q => (step q).unique l j⟩
  exact ⟨_,d,fun _ w => step (d.2 _ w).2⟩

end IU13B2.Dyadic.InternalTree.Loom
