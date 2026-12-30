import B2OwnPlayCore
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


structure boardReadout (V : ZFCModel.{0}) (P G Q L D₀ D₁ B u n x y M₁ J r x₁ : V.obj) : Prop where
  label : u = boardPoint V V.empty n x y M₁ J
  valid : boardCore V P G n x y M₁ J
  first : inkStep V n x x₁
  reply : V.atPair Q (V.app L u) r
  member : V.mem r P
  light : V.mem u B ↔ V.mem n x₁
  zero : V.app D₀ u = boardNext V n x₁ y M₁ J (V.app L u) r
  one : V.app D₁ u = boardNext V n x₁ (V.adjoin y n) M₁ J (V.app L u) r

structure boardRun (V : ZFCModel.{0}) (P G Q L D₀ D₁ B Y : V.obj) : Prop where
  play : playMachine V Y (boardStart V) D₀ D₁
  names : V.Map L Y P
  look : ∀ u, V.mem u Y → ∃ n x y M₁ J r x₁, boardReadout V P G Q L D₀ D₁ B u n x y M₁ J r x₁

theorem boardDrivers.observe
    (p : boardDrivers V Y f L D₀ D₁ B) (e : V.Map f A G₁) (w : V.mem u Y)
    (v : u = boardPoint V V.empty n x y M₁ J)
    (s : boardCore V P G₁ n x y M₁ J)
    (i : inkStep V n x x₁) (j : V.atPair Q (V.app L u) r) (g : V.mem r P)
    (b : boardZero V f u (V.app L u) (boardNext V n x₁ y M₁ J (V.app L u) r))
    (q : boardOne V f u (V.app L u) (boardNext V n x₁ (V.adjoin y n) M₁ J (V.app L u) r)) :
    boardReadout V P G₁ Q L D₀ D₁ B u n x y M₁ J r x₁ := by
  have z := boardAdvance.unique e (p.zero _ w) b
  refine ⟨v,s,i,j,g,?_,z,boardAdvance.unique e (p.one _ w) q⟩
  rw [p.lit _ w,z,v,boardNext,boardLit.read]

end IU13B2.Dyadic.InternalTree.Loom
