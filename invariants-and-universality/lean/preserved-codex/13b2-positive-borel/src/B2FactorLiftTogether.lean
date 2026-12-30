import B2FactorLiftRange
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


variable {g₀ g₁ g₂ C C' P' p' h₀ h₁ N₁ N₂ E₀ F₀ S₀ : V.obj}
variable (y₀ : pairedLift V η H σ H' A B X T f I K Z P E F W p ℓ e N₁ N₂ T' W' p' ℓ')

variable {M₁ M₂ M₃ : V.obj}

include y₀ in
theorem pairedLift.matching (h : liftedValues V X T T' I K f p e p' j)
    (d : entryPick V T' (V.app e I) W' p' R)
    (l : chartHull V M₁ M₂ M₃ β) (w : chartOn V β T' π)
    (ta : V.mem T' M₂) (ra : V.mem R M₂)
    (v : ∀ z, V.mem z M₂ → V.mem z (V.app e I) → carried V N₁ e β u z)
    (v₁ : ∀ z, V.mem z M₂ → V.mem z (V.app e B) → carried V N₁ e β u z)
    (b : returnCut V A k ℓ i I K E F W p B f L q)
    (b' : returnCut V A k ℓ' i' (V.app e I) K (V.app e E) (V.app e F) W' p'
      (V.app e B) (V.app e f) (V.app e L) (V.app e q))
    (la : V.mem L N₁) (qa : V.mem q N₁) (ba : V.mem (V.app e B) M₂)
    (bt : V.mem B T) (by' : V.mem (V.app e B) T') :
    ∃ g, Elementary V (V.app β T') T g ∧
      (∀ x, V.mem x (V.app β T') → V.app j (V.app g x) = V.app π x) ∧
      ∀ x, V.mem x (V.app β (V.app e B)) → V.mem x (V.app β T') ∧ V.app g x = V.app u x := by
  obtain ⟨g,r,a⟩ := y₀.ascend h d l w ta ra v
  refine ⟨g,r,a,?_⟩
  intro x z
  obtain ⟨y,m,rfl⟩ := l.c.maps.2 _ (l.c.transitive _ (l.c.maps.1.2 _ ba).1 _ z)
  have yb := (l.c.reflects m ba).mp z
  have s' := v₁ y m yb
  have yu := (y₀.side.arrow.mem_iff s'.1 y₀.carrier).mp (by rw [s'.2]; exact yb)
  have yt := y₀.far.target _ by' _ yb
  have z' := (l.c.reflects m ta).mpr yt
  refine ⟨z',h.2.1 _ _ (r.1.2 _ z').1 (y₀.near.target _ bt _ yu) ?_⟩
  rw [a _ z',w.read l m yt ta,y₀.agrees h b b' la qa yu,s'.2]

end IU13B2.Dyadic.InternalTree.Loom
