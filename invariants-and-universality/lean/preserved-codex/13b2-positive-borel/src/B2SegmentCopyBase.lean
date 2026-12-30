import B2SegmentCopyPolicy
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


theorem returnSlice.fixedCut (r : returnSlice V X Q k w T i I K E F W q)
    (c : subtreeCarrier V Q T i k w I K Z P E F W q) (ct : omegaRosterClosed V T)
    (h : Inaccessible V η) (v : levels V η H) (m : V.mem k η) (t : V.mem (V.app H η) Q) :
    ∃ B f L p, returnCut V (V.app H η) k w i I K E F W q B f L p ∧ omegaRosterClosed V B := by
  have a := v.ordinals h.1.1 (at_top _ _) _ m
  have b := tuplesLow v h m (fun z => (c.owns.tuples z).mp)
  have tx := v.trans h.1.1 (at_top _ _)
  obtain ⟨B,_,f,_,L,_,p,_,e,d,s,u,y⟩ := r _ t tx a b (returnClosed.rank h v b _)
  have im := (map_at c.arrow.1 e.1).symm
  have eq (x) (z : V.mem x (V.app H η)) : V.app f x = V.app i x :=
    (map_at c.arrow.1 (e.2.2.2.1 _ _ (e.2.2.1.2 _ z).2)).symm
  obtain ⟨f',ef,read⟩ := fixedRestrict c.arrow c.trans c.target t
  rw [← im] at ef
  have el : Elementary V (V.app H η) B f :=
    V.map_ext ef.1 e.2.2.1 (fun _ l => (read _ l).trans (eq _ l).symm) ▸ ef
  refine ⟨B,f,L,p,⟨tx,e.2.1,el,im,eq,fun _ z => map_at el.1 (e.2.2.2.2.1 _ z),
    by rw [eq _ a]; exact c.jump,(subtreeRead.iff el.1).mp s,d,u,?_⟩,?_⟩
  · exact fun _ z => (map_at c.classes.map (y _ _ (d.map.2 _ z).2)).symm
  rw [im]
  have om := rank_omega_mem h v
  have oq := c.trans _ t _ om
  exact ct.part c.target (c.arrow.1.2 _ t).1 ((widthClosed.image c.arrow c.trans c.target oq t).mp
    (fun _ f₀ mf => returnClosed.rank h v om _ _ oq (fun _ z => z) _ f₀ mf))

theorem sharedSeed.form (s₁ : sharedSeed V Q k w)
    (a : Inaccessible V η) (v : levels V η H) (eq : A = V.app H η)
    (b : Inaccessible V σ) (l : levels V σ H') (x : X = V.app H' σ)
    (m : V.mem k η) (z : V.mem w σ) (t : V.mem A Q) (t' : V.mem A X)
    (g : scaleCodes V Q) (g₁ : hasDiagonal V Q) :
    ∃ s : returnData V, ∃ T i W p, s.formed Q A X k w T i W p ∧ sharedRank V Q T w := by
  subst A X
  obtain ⟨⟨_,T,i,I,K,Z,P,E,F,W,q,c,rank,ct,re,rf,cov,r⟩⟩ := s₁
  obtain ⟨B,f,L,p,d,cb⟩ := r.fixedCut c ct a v m t
  obtain ⟨_,u,y⟩ := c.owns.raise v a (c.trans _ t) m l b z
  have br := d.bridge c a v rfl m u y re rf cov
  have base : lowCopy V (V.app H η) B f k w I K Z P E F L p :=
    ⟨c.owns.less,ord_mem b.1.1 z,c.owns.labels,c.owns.tuples,br,d.classes,d.fixes,d.jump,d.span⟩
  exact ⟨⟨B,f,I,K,Z,P,E,F,L,p⟩,T,i,W,q,⟨⟨c,d⟩,ct,cb,base,base.mounted a v rfl c.owns g g₁ t,t'⟩,rank⟩

end IU13B2.Dyadic.InternalTree.Loom
