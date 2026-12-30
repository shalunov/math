import B2OwnPlayMenu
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


theorem boardRows.same (p : boardRows V M₁ M₂ n) (h : V.Map M₁ n P)
    (w : V.Map M₂ V.omega P) (l : V.mem i n) : V.app M₁ i = V.app M₂ i :=
  (map_at w ((p _ l _).mp (h.2 _ l).2)).symm

theorem boardMenu.trace (z : boardMenu V δ P S₁ S₂ d Y R)
    (p : V.Map U V.omega Y) (w : V.Map d P δ)
    (v : boardAt V V.empty U n a b M₁ J) (h : boardCore V P G₁ n a b M₁ J)
    (k : boardPrefix V V.empty U M₂ J₂ n)
    (s : MatchesWord V a x n) (t : MatchesWord V b y n)
    (j : V.Map M₂ V.omega P) (e : V.Map J₂ V.omega P) (g : V.mem m P) :
    V.atPair R (V.app U n) m ↔ legalLetter V δ V.empty S₁ S₂ x y M₂ J₂ n m ∧
      ∀ i, V.mem i V.omega → n = V.succ i → V.mem (V.app d (V.app M₂ i)) (V.app d m) := by
  have u := (p.2 _ h.time).1
  rw [map_at p v] at u ⊢
  obtain ⟨r,q⟩ := k.rows v h j e
  rw [z _ _ _ _ _ u _ g,canIssue.exact h.issues w h.time g]
  constructor
  · rintro ⟨a₁,b₁⟩
    refine ⟨a₁.changeVisible h.time s t r q,?_⟩
    intro i l o
    rw [←r.same h.issues j (o.symm ▸ at_top _ _)]
    exact b₁ _ l o
  rintro ⟨a₁,b₁⟩
  refine ⟨a₁.changeVisible h.time (fun _ l => (s _ l).symm) (fun _ l => (t _ l).symm)
    (fun _ l _ => (r _ l _).symm) (fun _ l _ => (q _ l _).symm),?_⟩
  intro i l o
  rw [r.same h.issues j (o.symm ▸ at_top _ _)]
  exact b₁ _ l o

end IU13B2.Dyadic.InternalTree.Loom
