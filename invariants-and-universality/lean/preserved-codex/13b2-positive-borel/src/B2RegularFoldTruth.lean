import B2RegularFoldRestrict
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


theorem foldTruth.regular (h : Inaccessible V η) (v : levels V η H)
    (l : rowLimit V θ L) (wθ : V.mem V.omega θ) (bθ : V.sub (V.app L θ) (V.app H η))
    (a : V.mem A (V.app L θ)) (b : V.mem B (V.app L θ)) (e : Elementary V A B j) :
    foldTruth V (V.app L θ) V.omega A B j := by
  have tx := l.levelsOk.trans l.ord (at_top _ _)
  refine ⟨e.1,(foldInj.iff e.1).mpr e.2.1,?_⟩
  intro n p
  have m := tx _ (l.levelsOk.ordinals l.ord (at_top _ _) _ wθ) _ p
  obtain ⟨U,_,s⟩ := foldTuples.rank h v (bθ _ a) (bθ _ m)
  obtain ⟨W,_,t⟩ := foldTuples.rank h v (bθ _ b) (bθ _ m)
  have u := l.space m a s
  have w := l.space m b t
  obtain ⟨_,_,f₀⟩ := foldLeast.build h v (bθ _ u) (bθ _ w) s t
  obtain ⟨P,y,r⟩ := f₀.restrict l u w
  refine ⟨U,u,W,w,P,y,fun _ _ => s _,fun _ _ => t _,
    r.closed s t (innerRules.rank l.levelsOk) tx m (fun _ q _ R₀ => rank_subset_mem l.levelsOk q R₀) u w,?_⟩
  intro D E z f g q l d
  apply e.2.2 _ p _ _ s t _ _ ((r _ _).mp z).2.2 _ _ g l
  intro i a₁
  obtain ⟨x,x₁,y,y₁,k⟩ := d _ a₁
  rw [map_at ((s _).mp g) x₁,map_at e.1 y₁,map_at ((t _).mp l) k]



end IU13B2.Dyadic.InternalTree.Loom
