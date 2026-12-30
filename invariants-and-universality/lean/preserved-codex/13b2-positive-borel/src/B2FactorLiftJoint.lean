import B2FactorLiftTogether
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



def returnData.edge (d : returnData V) (X A k w T i W p : V.obj) :=
  subtreeCarrier V X T i k w d.I d.K d.Z d.P d.E d.F W p ∧
  returnCut V A k w i d.I d.K d.E d.F W p d.B d.f d.L d.q

def returnData.lower (s : returnData V) (π u : V.obj) : returnData V :=
  ⟨lowered V π u s.B,lowered V π u s.f,lowered V π u s.I,s.K,s.Z,
   lowered V π u s.P,lowered V π u s.E,lowered V π u s.F,lowered V π u s.L,lowered V π u s.q⟩

variable {s₁ : returnData V}

theorem returnData.edge.fiber (l : s₁.edge X A k w T i W p)
    (u : s₁.base A k w) (h : Inaccessible V η) (v : levels V η H) (a : A = V.app H η)
    (b : Inaccessible V σ) (m : levels V σ H') (x : X = V.app H' σ) :
    fiberModel V η H σ H' A s₁.B X T s₁.f s₁.I s₁.K s₁.Z s₁.P s₁.E s₁.F W p w := by
  have o := l.1.owns
  have r := l.1.classes
  unfold returnData.base at u
  exact ⟨h,v,a,b,m,x,o.labels,fun x t => by
    obtain ⟨n,r,q⟩ := (o.tuples _).mp t
    exact ⟨_,_,r,q⟩,o.unary.input,u.bridge,r.classes,l.1.target,r.map,r.onto,r.read⟩

theorem returnData.lifts (s₀ : returnData V)
    (r : ∀ z ∈ s₀.values w, carried V Y e π u z) :
    V.app e (lowered V π u w) = w ∧
    returnData.mk (V := V) (V.app e (s₀.lower π u).B) (V.app e (s₀.lower π u).f)
     (V.app e (s₀.lower π u).I) s₀.K s₀.Z (V.app e (s₀.lower π u).P)
     (V.app e (s₀.lower π u).E) (V.app e (s₀.lower π u).F)
     (V.app e (s₀.lower π u).L) (V.app e (s₀.lower π u).q) = s₀ := by
  have a (z) (m : z ∈ s₀.values w) : V.app e (lowered V π u z) = z := (r _ m).2
  refine ⟨a _ (by simp [values,lowData]),?_⟩
  unfold lower
  simp only
  rw [a s₀.B (by simp [values,lowData]),a s₀.f (by simp [values,lowData]),
    a s₀.I (by simp [values,lowData]),a s₀.P (by simp [values,lowData]),
    a s₀.E (by simp [values,lowData]),a s₀.F (by simp [values,lowData]),
    a s₀.L (by simp [values,lowData]),a s₀.q (by simp [values,lowData])]

end IU13B2.Dyadic.InternalTree.Loom
