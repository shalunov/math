import B2OwnRoundCap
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


variable {X₁ j₁ i₁ B' f₁ p₂ k₂ n₂ u₂ v₂ N₂ m₂ : V.obj}


theorem roundData.rootSpace (a : roundData G a₀ D κ c Z₂ q Z₀ G₁ W₁ Z₁ d X₁ ξ γ H A' j₁ i₁ τ W A₀ B₀ β B' K L Q)
    (p : upperPath V D T i δ a₀.H)
    (bound : V.mem θ δ) (md : V.mem μ δ) (tag : m = V.ordered μ (V.ordered y N))
    (act : V.atPair (V.app i K) (V.ordered f₁ m) (V.app i j₁)) :
    ∃ ℓ, V.mem θ ℓ ∧ V.mem μ ℓ ∧ V.mem ℓ δ ∧ Inaccessible V ℓ ∧ letterSpace V T μ N m ℓ := by
  obtain ⟨χ,cd,C,tc,v,mem⟩ := a.cap p act
  have l := a.large
  have o := l.1.1.1
  obtain ⟨η,h,ed,ce,r,_⟩ := a₀.highRank l (a₀.levelsOk.ordinals o (at_top _ _) _ md) cd
  have me := ordinal_in_actual_rank o a₀.levelsOk (below_top ed) (ord_mem o md) r
  obtain ⟨ℓ,b,ld,el,s,_⟩ := a₀.highRank l (a₀.levelsOk.ordinals o (at_top _ _) _ bound) ed
  have tl := ordinal_in_actual_rank o a₀.levelsOk (below_top ld) (ord_mem o bound) s
  have dt : V.mem δ T := p.fixed ▸ (p.arrow.1.2 _ p.height).1
  obtain ⟨A,v',lev,tr,_,j⟩ := p.tower.1 _ (p.target _ dt _ ed) h.1.1
  have ym := tr _ (j _ ce _ tc v) _ mem
  have split {x y} := @sharp_ambient_ordered_mem_fields V _ x y tr
  subst m
  exact ⟨ℓ,tl,b.1.1.1 _ el _ me,ld,b,η,A,el,me,h,v',lev,(split (split ym).2).2,ym⟩

end IU13B2.Dyadic.InternalTree.Loom
