import B2KernelMembership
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



def faithfulReturn (V : ZFCModel.{0}) (Q A X Y k ℓ : V.obj) :=
  ∃ T i I K Z P E F W q B f L g,
    subtreeCarrier V Q T i k ℓ I K Z P E F W q ∧
    returnCut V A k ℓ i I K E F W q B f L g ∧
    subtreeOwner V X k ℓ I K Z P E F ∧
    V.Map E (V.power K) (V.power I) ∧ V.Map F (V.power Z) (V.power P) ∧
    ∃ D R α r U p,
      rankedRoster V X I K E F D R α r U p ∧ V.sub L D ∧
      V.mem D Y ∧ V.mem R Y ∧ V.mem α Y ∧ V.mem r Y ∧ V.mem U Y ∧ V.mem p Y ∧
      V.isTrans U ∧ V.Map p D U ∧ V.Onto p D U ∧ subtreeMembership V F p ∧
      ∀ x y, V.mem x D → V.mem y D → (V.app p x = V.app p y ↔
        ∀ z, V.mem z D → (ShortExtenderRead V F z x false ↔ ShortExtenderRead V F z y false))

theorem rankedReturn.faithful (r : rankedReturn V Q A X Y k ℓ)
    (h : Inaccessible V η) (v : levels V η H) (a : A = V.app H η)
    (y : Inaccessible V σ) (w : levels V σ H') (x : X = V.app H' σ)
    (m : V.mem k η) : faithfulReturn V Q A X Y k ℓ := by
  subst A X
  obtain ⟨T,i,I,K,Z,P,E,F,W,q,B,f,L,g,c,d,e,s',t,D,R,α,u,U,p,b,l,n,o,k',u',y',p'⟩ := r
  have k₀ := tuplesLow v h m (fun x => (c.owns.tuples x).mp)
  have z := d.classes.congruence h v k₀ d.target y w e.unary.input b.reps
  exact ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,c,d,e,s',t,_,_,_,_,_,_,b,l,n,o,k',u',y',p',
    b.trans,b.collapse.2.1.map,b.onto,b.membership z,fun _ _ i j => b.trace i j z⟩


end IU13B2.Dyadic.InternalTree.Loom
