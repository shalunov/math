import B2DecodeBoth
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


def codedReturn (V : ZFCModel.{0}) (Q A X Y k ℓ : V.obj) :=
  ∃ T i I K Z P E F W q B f L g,
    subtreeCarrier V Q T i k ℓ I K Z P E F W q ∧
    returnCut V A k ℓ i I K E F W q B f L g ∧ seedBridge V A B f I K Z P E F ∧
    ∃ D R α r U p j, rankedRoster V X I K E F D R α r U p ∧
    V.mem D Y ∧ V.mem R Y ∧ V.mem α Y ∧ V.mem r Y ∧
    V.mem U Y ∧ V.mem p Y ∧ V.mem j Y ∧ fiberConstants V X U K p j ∧
    subtreeCarrier V X U j k ℓ I K Z P E F D p ∧
    returnCut V A k ℓ j I K E F D p B f L g ∧ commonCode V X Q T U ℓ B L g

theorem cofinalReturn.code (r : cofinalReturn V Q A X Y k ℓ)
    (h : Inaccessible V η) (v : levels V η H) (a : A = V.app H η)
    (k₀ : V.mem k η) (o : V.Ordinal ℓ) (x : scaleCodes V X) (p : V.mem A X)
    (e : Elementary V X Q π) (q₀ : V.mem A Q) :
    codedReturn V Q A X Y k ℓ := by
  subst A
  obtain ⟨T,i,I,K,Z,P,E,F,W,q,B,f,L,g,c,d,s',D,R,α,t,U,u,j,l,m,n,b,y,v₁,v₂,v₃,z,c',d'⟩ := r
  have a := scaleCodes.rank h v
  have k₁ := v.ordinals h.1.1 (at_top _ _) _ k₀
  have hq := x.image c.trans e p
  have x₁ := x.ofReturn c' d' p
  have q₁ := hq.ofReturn c d q₀
  have t₁ := c.common d hq q₀ k₁ o (stageSquare.rank v h k₀ Q) a
  have u₁ := c'.common d' x p k₁ o (stageSquare.rank v h k₀ X) a
  have bt : V.mem B T := by rw [d.image]; exact (c.arrow.1.2 _ q₀).1
  have bu : V.mem B U := by rw [d'.image]; exact (c'.arrow.1.2 _ p).1
  exact ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,c,d,s',_,_,_,_,_,_,_,l,m,n,b,y,v₁,v₂,v₃,z,c',d',
    x₁,q₁,t₁,u₁,⟨bt,bu⟩,u₁.lift (hq.outside _ q₁.2.1),t₁.lift (x.outside _ x₁.2.1),
    u₁.lift (c.target _ bt),t₁.lift (c'.target _ bu)⟩

end IU13B2.Dyadic.InternalTree.Loom
