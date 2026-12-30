import B2OwnAlgebraJoint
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


def takesValues (V : ZFCModel.{0}) (A f : V.obj) :=
  ∀ x y, V.mem x A → soleValue V f x y → V.mem y A

theorem parameterHull.build (p : orderedClosed V X) (s : V.sub V.omega X)
    (params : List V.obj) :
    ∃ A, V.sub X A ∧ V.AtMost A X ∧ orderedClosed V A ∧ ∀ f ∈ params, takesValues V A f := by
  have l := chartFour (V := V) (fun r X f g _ => afterGraph V X f g r)
    (by unfold afterGraph; sets16410)
  have t := chartFour (V := V) (fun r X f g _ => ∀ i p q, i = V.ordered p q →
      V.mem p X → V.mem q X → ∀ z, V.atPair r i z ↔
        ∃ x y, V.atPair f p x ∧ V.atPair g q y ∧ z = V.ordered x y) (by sets16410)
  obtain ⟨I,a⟩ := V.relate X X (V.env X) (fun s => s 0 = s 1) (by sets16410)
  change V.Rel X X I (fun x y => x = y) at a
  obtain ⟨P,K,T,f,c,k,u,g,d,e⟩ :=
    ((chartRules.available V).both (l.both t)).realize (X :: I :: params)
  have h : chartHull V P K T f := ⟨c,k,g⟩
  have xk := u X (by simp)
  have ik := u I (by simp)
  obtain ⟨A,b⟩ := parameterHull.exists_set V K X
  refine ⟨A,?_,b.bound h.sourceCount s p,?_,?_⟩
  · intro x v
    exact (b _).mpr ⟨I,x,ik,v,(a.2 _ _ v v).mpr rfl,fun _ w => (relationAt a w).2.2.symm⟩
  · intro x y i j
    obtain ⟨l,a,m,v,v'⟩ := (b _).mp i
    obtain ⟨r,w,n,z,z'⟩ := (b _).mp j
    obtain ⟨G,g₀,g₁⟩ := e _ _ _ _ xk m n ik (by
      obtain ⟨R,j⟩ := pairGraph.make V X l r
      refine ⟨R,?_⟩
      rintro i p q rfl
      exact j p q)
    have gg : pairGraph V X l r G := fun p q => g₁ _ p q rfl
    exact (b _).mpr ⟨G,_,g₀,p _ _ v z,gg.sole v z v' z'⟩
  intro r m x y i j
  obtain ⟨l,a,n,v,v'⟩ := (b _).mp i
  obtain ⟨G,g₀,g₁⟩ := d _ _ _ _ xk n (u _ (by simp [m])) ik (afterGraph.make V X l r)
  exact (b _).mpr ⟨G,a,g₀,v,g₁.sole v v' j⟩

end IU13B2.Dyadic.InternalTree.Loom
