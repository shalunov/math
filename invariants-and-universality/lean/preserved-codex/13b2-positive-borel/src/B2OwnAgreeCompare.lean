import B2OwnTruthActual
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


variable {S₀ : returnData V} {U' g₀ g₁ g₂ h₀ h₁ h₂ C C' D₁ D₂ a' b' c' : V.obj}
variable (q₀ : ownedQuotient V Z X j δ H A η k w T L p S₀)


include q₀ in
theorem ownedQuotient.constantCompare (d : fiberConstants V X T S₀.K p i)
    (e : ownedIndex V A S₀ a D) (m : V.Map g₀ D X)
    (z : V.mem x X) (eq : ∀ b, V.mem b D → V.app g₀ b = x) :
    fiberValue V p g₀ a = V.app i x := by
  obtain ⟨g,n,v,t⟩ := d.2 x z
  have g₁ := q₀.constantOwned e.dom z m eq
  have g₂ := q₀.constantOwned q₀.emptyIndex.dom z n v
  obtain ⟨b,R,u,w,k',ua,wa,r,s'⟩ := q₀.joint e q₀.emptyIndex
  obtain ⟨h,hx,l,y⟩ := q₀.constant k'.dom z
  rw [← t,← q₀.reindex k' e ua r hx g₁ l m (fun _ d' =>
    (y _ d').trans (eq _ (r.1.2 _ d').1).symm)]
  exact q₀.reindex k' q₀.emptyIndex wa s' hx g₂ l n
    (fun _ d' => (y _ d').trans (v _ (s'.1.2 _ d').1).symm)

include q₀ in
theorem ownedQuotient.includes : V.sub S₀.L L := by
  intro x l
  obtain ⟨f,s,D,B,rfl,y,h,r,v,i,m⟩ := q₀.bridge.short.classes.entry l
  exact (q₀.reps.2 _ (q₀.sub _ y) _ h).mpr ⟨_,_,r,v,i,fixedMapUp q₀.sub m⟩

include q₀ in
theorem ownedQuotient.lowRep (e : ownedIndex V A S₀ a D)
    (x : V.mem f A) (m : V.Map f D A) : V.mem (V.ordered f a) S₀.L := by
  obtain ⟨_,r,g⟩ := q₀.bridge.unary.total
  have d := (g.2 _ ((r _).mpr ⟨q₀.sub _ e.dom,e.sub⟩)).2
  obtain ⟨_,t,b⟩ := q₀.bridge.unary.read _ _ d
  rw [← map_at q₀.bridge.core.graph t] at b
  exact (q₀.bridge.short.classes.2 _ x _ e.label).mpr ⟨_,_,d,(b _ e.label).mpr e.hit,e.sub,m⟩

end IU13B2.Dyadic.InternalTree.Loom
