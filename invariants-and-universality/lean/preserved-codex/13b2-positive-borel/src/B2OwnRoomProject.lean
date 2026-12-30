import B2OwnShiftOpen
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


variable {J₁ U₁ E₁ C₁ R₁ F₁ A₁ L₀ L₁ D₀ D₁ E₀ W₀ R₀ : V.obj}
variable {a₂ : issuedArena G a₀ ξ}

/-- This projection only uses the level tree. In particular it applies to
    the delayed sign, whose nodes do not coincide with the original tags. -/
theorem runProgram.sectionOn
    (s₄ : runProgram V L I J U F P T E z G₁ K F₁ A f X D)
    (a : axisHeights V δ ξ χ H J₀ Y η) (x₀ : V.app L V.empty = V.app H χ)
    (h₀ : V.mem K η) (e : nodeIssuers V L I J W)
    (l : levelTree V ξ (sectionLevels V B x y))
    (t : markedWords V L I J X R d)
    (s₂ : ∀ n g, V.mem n V.omega → StageArrow V J V.empty n g → V.mem n X →
      V.mem (V.app R n) (V.app g (V.app (sectionLevels V B x y) (V.app d n)))) :
    copiedSection V (scaleRequests V) ξ (sectionLevels V B x y) := by
  obtain ⟨_,_,_,r,c,i⟩ := e.uniform s₄.frame
    (fun _ i => s₄.frame.towersAtCard a.size a.levelsOk x₀ i)
  obtain ⟨W₁,u,q,o,s⟩ := s₄.labels t
  refine (a.scene s₄.frame x₀ r c i).project a.room a.target l u o ?_ ?_ (sectionLevels.read V B x y).1
  · intro _
    rw [s]
    exact a.room.rank.ord.2.1 _ a.room.lower _ h₀ _ (s₄.base.plan.ranks.2 _ s₄.base.plan.start).1
  intro n g w ar y
  rw [q _ w y]
  exact s₂ _ _ w ar y

end IU13B2.Dyadic.InternalTree.Loom
