import B2OwnPlayTotal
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


def boardLit (V : ZFCModel.{0}) (o a b : V.obj) :=
  ∃ n x y M₁ J k x₁ y₁ M₂ J₂, a = boardPoint V o n x y M₁ J ∧
    b = boardPoint V o k x₁ y₁ M₂ J₂ ∧ V.mem n x₁

theorem boardLit.read : boardLit V a (boardPoint V a n x y M₁ J)
    (boardPoint V a k x₁ y₁ M₂ J₂) ↔ V.mem n x₁ := by
  constructor
  · rintro ⟨_,_,_,_,_,_,_,_,_,_,t,u,v⟩
    obtain ⟨_,rfl,_,_,_,_⟩ := boardPoint.inj t
    obtain ⟨_,_,rfl,_,_,_⟩ := boardPoint.inj u
    exact v
  exact fun v => ⟨_,_,_,_,_,_,_,_,_,_,rfl,rfl,v⟩

structure boardDrivers (V : ZFCModel.{0}) (Y f L D₀ D₁ B : V.obj) : Prop where
  play : playMachine V Y (boardStart V) D₀ D₁
  zero : ∀ u, V.mem u Y → boardZero V f u (V.app L u) (V.app D₀ u)
  one : ∀ u, V.mem u Y → boardOne V f u (V.app L u) (V.app D₁ u)
  lit : ∀ u, V.mem u Y → (V.mem u B ↔ boardLit V V.empty u (V.app D₀ u))

theorem boardLit.make (v : V.Map D₀ Y Y) :
    ∃ B, ∀ u, V.mem u Y → (V.mem u B ↔ boardLit V V.empty u (V.app D₀ u)) := by
  obtain ⟨B,h⟩ := V.cut Y (push V.empty (V.env D₀))
    (fun s => ∃ t, V.atPair (s 2) (s 0) t ∧ boardLit V (s 1) (s 0) t)
    (by unfold boardLit; simp only [boardPoint.components]; sets16410)
  change ∀ x, V.mem x B ↔ V.mem x Y ∧ ∃ t, V.atPair D₀ x t ∧ boardLit V V.empty x t at h
  refine ⟨B,fun x w => ?_⟩
  rw [h]
  constructor
  · rintro ⟨_,t,a,b⟩
    rwa [map_at v a]
  exact fun l => ⟨w,_,(v.2 _ w).2,l⟩

end IU13B2.Dyadic.InternalTree.Loom
