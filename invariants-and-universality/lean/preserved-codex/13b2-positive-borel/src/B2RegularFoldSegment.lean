import B2RegularFoldTruth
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


theorem foldLaw.segment (h : Inaccessible V η) (v : levels V η H)
    (l : rowLimit V θ L) (wθ : V.mem V.omega θ) (bθ : V.sub (V.app L θ) (V.app H η))
    (cθ : V.Cofinality θ θ) : foldLaw V (V.app L θ) V.omega := by
  intro k a o D d Z z j _ Q _ r
  have t := widthGuard.up h v o (bθ _ a) (widthGuard.enlarge l a r.1 _)
  obtain ⟨Y,i,π,u,m,e,q,b,c,f,w,p,s,y⟩ := r.hull o ⟨t.1,.inr t.2.1⟩
  obtain ⟨g,n,sur⟩ := V.onto_of_small y ⟨_,w⟩
  have ym := wideTrans (ordinal_in_actual_rank l.ord l.levelsOk (at_top _ _) o a) cθ l.levelsOk y u
  refine ⟨Y,ym,i,l.function d ym m,π,l.function ym z b.1,
    g,l.function a ym n,u,m,foldCount.iff.mpr e,foldCount.iff.mpr q,
    foldTruth.regular h v l wθ bθ ym z b,c,f,w,p,s,n,?_⟩
  intro x m₀
  obtain ⟨a,j,rfl⟩ := sur _ m₀
  exact ⟨a,j,(n.2 _ j).2⟩

theorem foldCap.segment (h : Inaccessible V η) (v : levels V η H)
    (l : rowLimit V θ L) (wθ : V.mem V.omega θ) (m : V.mem (V.app L θ) (V.app H η))
    (r : stageRegular V (V.app H η) θ) (a : V.mem θ (V.app H η)) 
    (d : stageLevel V (V.app H η) θ (V.app L θ)) : foldCap V (V.app L θ) V.omega := by
  intro k u o z
  have b := v.trans h.1.1 (at_top _ _) _ m _ u
  obtain ⟨Q,q,s,t,y,p,_,f,g⟩ := foldCap.rank h v k b o (widthGuard.enlarge l u z _)
  obtain ⟨e,j⟩ := ((segmentTower.rank h v θ a l.ord wθ r _ m d).2 _ u o).2 _ q s
  exact ⟨Q,e,j,t,y,p,l.function e u f,f,g⟩

end IU13B2.Dyadic.InternalTree.Loom
