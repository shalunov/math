import B2FactorLiftEqual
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


variable {g₀ g₁ g₂ C C' P' p' h₀ h₁ N₁ N₂ E₀ F₀ S₀ : V.obj}
variable (y₀ : pairedLift V η H σ H' A B X T f I K Z P E F W p ℓ e N₁ N₂ T' W' p' ℓ')

include y₀ in
theorem pairedLift.unique (i : fiberIndex V I K f a D) (m : V.Map g₀ D X)
    (h : factorRelation V W p e p' (fiberValue V p g₀ a) y) :
    y = fiberValue V p' g₀ (V.app e a) := by
  obtain ⟨w,r,u,b,t,v,d,rfl,l,rfl,z⟩ := h
  obtain ⟨g,s',D',B',eq,_,ts,j₀,j₁,c,n⟩ := y₀.near.reps.entry r
  obtain ⟨rfl,rfl⟩ := ordered_inj (M:=V) eq
  obtain ⟨_,k,h₁⟩ := y₀.near.base.first _ _ j₀
  have m' : fiberIndex V I K f t D' :=
    ⟨ts,c,by rw [map_at y₀.near.base.arrow.1 k]; exact (h₁ _ ts).mp j₁⟩
  rw [← map_at y₀.side.arrow.1 l] at z
  exact (map_at y₀.far.map z).symm.trans ((y₀.equal m' i n m).mp (map_at y₀.near.map u))

include y₀ in
theorem pairedLift.make :
    ∃ j, liftedValues V X T T' I K f p e p' j := by
  obtain ⟨R,r⟩ := V.relate T T' (push W (push p (push e (V.env p'))))
    (fun s => factorRelation V (s 2) (s 3) (s 4) (s 5) (s 0) (s 1))
    (by unfold factorRelation; sets16410)
  change V.Rel T T' R (factorRelation V W p e p') at r
  obtain ⟨j,q,b⟩ := select r (by
    intro x z
    obtain ⟨a,D,g,i,m,rfl⟩ := y₀.near.pull z
    exact ⟨_,y₀.far.value (y₀.index i) m,y₀.point i m⟩)
  have h a D g (i : fiberIndex V I K f a D) (m : V.Map g D X) :=
    y₀.unique i m (b _ (y₀.near.value i m))
  refine ⟨j,q,?_,h⟩
  intro x y x₁ y₁ u
  obtain ⟨a,D,g,i,m,rfl⟩ := y₀.near.pull x₁
  obtain ⟨b,C,t,k,n,rfl⟩ := y₀.near.pull y₁
  rw [h _ _ _ i m,h _ _ _ k n] at u
  exact (y₀.equal i k m n).mpr u

end IU13B2.Dyadic.InternalTree.Loom
