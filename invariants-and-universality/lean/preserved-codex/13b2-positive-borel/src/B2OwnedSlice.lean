import B2OwnedClosure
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


theorem returnSlice.owned
    (r : returnSlice V X Q k w T i I K E F W q)
    (c : subtreeCarrier V Q T i k w I K Z P E F W q)
    (m : V.mem A Q) (t : V.isTrans A) (a : V.mem k A)
    (b : V.mem K A) (cl : returnClosed V X A K) :
    ∃ B f L p, V.mem B X ∧ V.mem f X ∧ V.mem L X ∧ V.mem p X ∧
      returnCut V A k w i I K E F W q B f L p := by
  obtain ⟨B,mb,f,mf,L,ml,p,mp,e,d,s,u,y⟩ := r _ m t a b cl
  have im := (map_at c.arrow.1 e.1).symm
  have eq (x) (z : V.mem x A) : V.app f x = V.app i x :=
    (map_at c.arrow.1 (e.2.2.2.1 _ _ (e.2.2.1.2 _ z).2)).symm
  obtain ⟨f',ef,read⟩ := fixedRestrict c.arrow c.trans c.target m
  rw [← im] at ef
  have el : Elementary V A B f :=
    V.map_ext ef.1 e.2.2.1 (fun _ l => (read _ l).trans (eq _ l).symm) ▸ ef
  refine ⟨B,f,L,p,mb,mf,ml,mp,t,e.2.1,el,im,eq,fun _ z => map_at el.1 (e.2.2.2.2.1 _ z),
    by rw [eq _ a]; exact c.jump,(subtreeRead.iff el.1).mp s,d,u,?_⟩
  exact fun _ z => (map_at c.classes.map (y _ _ (d.map.2 _ z).2)).symm

theorem returnClosed.smaller (h : returnClosed V T A K) (s : V.sub X T) :
    returnClosed V X A K := fun D d b f t => h D (s _ d) b f (s _ t)

end IU13B2.Dyadic.InternalTree.Loom
