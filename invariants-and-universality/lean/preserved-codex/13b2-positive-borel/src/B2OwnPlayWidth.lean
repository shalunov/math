import B2OwnPlayDown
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


theorem canIssue.exact (v : V.Map M₁ n P) (w : V.Map d P δ)
    (nw : V.mem n V.omega) (u : V.mem m P) :
    canIssue V δ V.empty S₁ S₂ d n x y M₁ J m ↔
      legalLetter V δ V.empty S₁ S₂ x y M₁ J n m ∧
        ∀ i, V.mem i V.omega → n = V.succ i → V.mem (V.app d (V.app M₁ i)) (V.app d m) := by
  apply and_congr Iff.rfl
  constructor
  · rintro ⟨_,z,a⟩
    rw [map_at w z]
    exact (upToNow.exact v w nw).mp a
  exact fun s => ⟨_,(w.2 _ u).2,(upToNow.exact v w nw).mpr s⟩

theorem canIssue.agree (ι : Inclusion V N₀) (v : V.Map M₁ n P) (w : V.Map d P δ)
    (nw : V.mem n V.omega) (u : V.mem m P) :
    canIssue N₀ (ι.j δ) N₀.empty (ι.j S₁) (ι.j S₂) (ι.j d)
      (ι.j n) (ι.j x) (ι.j y) (ι.j M₁) (ι.j J) (ι.j m) ↔
    canIssue V δ V.empty S₁ S₂ d n x y M₁ J m := by
  rw [canIssue.exact v w nw u,
    canIssue.exact (lift_map ι v) (lift_map ι w) (ι.natural ▸ (ι.mem _ _).mpr nw) ((ι.mem _ _).mpr u)]
  refine and_congr ⟨legalLetter.downward ι,legalLetter.upward ι⟩ ?_
  rw [←ι.natural]
  apply transferAll ι
  intro i
  rw [←ι.succ]
  constructor
  · intro a q
    have l : V.mem i n := q.symm ▸ at_top _ _
    have b := a (congrArg ι.j q)
    rwa [lift_app ι v l,lift_app ι w (v.2 _ l).1,lift_app ι w u,ι.mem] at b
  intro a q
  have l : V.mem i n := (ι.inj _ _ q).symm ▸ at_top _ _
  rw [lift_app ι v l,lift_app ι w (v.2 _ l).1,lift_app ι w u,ι.mem]
  exact a (ι.inj _ _ q)

end IU13B2.Dyadic.InternalTree.Loom
