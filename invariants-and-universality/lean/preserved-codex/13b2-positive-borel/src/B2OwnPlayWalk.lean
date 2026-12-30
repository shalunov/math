import B2OwnPlayImages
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


def boardAdvance (V : ZFCModel.{0}) (a o₀ o₁ o₂ f s m t : V.obj) :=
  ∃ n x y M₁ J M₂ J₂ x₁ y₁ u v k,
    s = boardPoint V o₀ n x y M₁ J ∧ M₂ = recordAdd V M₁ n m ∧
    u = boardPoint V o₁ n x y M₂ J ∧ V.atPair f u v ∧
    v = boardPoint V o₂ n x₁ y M₂ J₂ ∧ k = V.succ n ∧
    ((a = o₀ ∧ y₁ = y) ∨ (a ≠ o₀ ∧ ∀ b, V.mem b y₁ ↔ V.mem b y ∨ b = n)) ∧
    t = boardPoint V o₀ k x₁ y₁ M₂ J₂

theorem boardAdvance.code (V : ZFCModel.{0}) (a o₀ o₁ o₂ f s m t : Nat) :
    V.D (fun z => boardAdvance V (z a) (z o₀) (z o₁) (z o₂) (z f) (z s) (z m) (z t)) := by
  unfold boardAdvance
  simp only [boardPoint.components,recordAdd.components,ne_eq]
  sets16410

theorem boardAdvance.unique
    (l : V.Map f A G₁)
    (e : boardAdvance V a o₀ o₁ o₂ f z m b)
    (h : boardAdvance V a o₀ o₁ o₂ f z m c) : b = c := by
  obtain ⟨n,x,y,M₁,J,_,J₂,x₁,y₁,_,_,_,rfl,rfl,rfl,t,rfl,rfl,r,rfl⟩ := e
  obtain ⟨_,_,_,_,_,_,J',x',y',_,_,_,p,rfl,rfl,t',rfl,rfl,r',rfl⟩ := h
  obtain ⟨_,rfl,rfl,rfl,rfl,rfl⟩ := boardPoint.inj p
  obtain ⟨_,_,rfl,_,_,rfl⟩ := boardPoint.inj ((map_at l t).symm.trans (map_at l t'))
  have yq : y₁ = y' := by
    rcases r with ⟨u,rfl⟩|⟨u,j⟩ <;> rcases r' with ⟨w,rfl⟩|⟨w,j'⟩
    · rfl
    · exact (w u).elim
    · exact (u w).elim
    exact V.laws.ext _ _ fun i => (j i).trans (j' i).symm
  rw [yq]

end IU13B2.Dyadic.InternalTree.Loom
