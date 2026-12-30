import B2CompressSmall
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



theorem subtreeRoster.entry (r : subtreeRoster V A I K E W) (u : V.mem x W) :
    ∃ f a D B, x = V.ordered f a ∧ V.mem f A ∧ V.mem a I ∧
      V.atPair E D B ∧ V.mem a B ∧ V.sub D K ∧ V.Map f D A := by
  obtain ⟨f,a,rfl,c,d⟩ := r.1 _ u
  obtain ⟨D,B,l,m,n,h⟩ := (r.2 _ c _ d).mp u
  exact ⟨_,_,_,_,rfl,c,d,l,m,n,h⟩

def subtreeOutput (V : ZFCModel.{0}) (b i k z : V.obj) :=
  ∃ x f a, V.atPair b i x ∧ x = V.ordered f a ∧ V.atPair f k z

theorem subtreeOutput.bounds (r : subtreeRoster V A I K E W) (u : V.Map b D W)
    (l : subtreeOutput V b i k z) : V.mem i D ∧ V.mem k K ∧ V.mem z A := by
  obtain ⟨x,f,a,h,e,d⟩ := l
  obtain ⟨m,n⟩ := pair_domain u h
  obtain ⟨f',a',_,_,p,_,_,_,_,s',q⟩ := r.entry n
  obtain ⟨rfl,rfl⟩ := ordered_inj (M:=V) (p.symm.trans e)
  exact ⟨m,s' _ (pair_domain q d).1,(pair_domain q d).2⟩

theorem subtreeOutput.unique (r : subtreeRoster V A I K E W) (u : V.Map b D W)
    (l : subtreeOutput V b i k z) (w : subtreeOutput V b i k y) : z = y := by
  obtain ⟨x,f,a,h,e,d⟩ := l
  obtain ⟨x',f',a',h',e',d'⟩ := w
  have e₁ := (map_at u h).symm.trans (map_at u h')
  obtain ⟨rfl,rfl⟩ := ordered_inj (M:=V) (e.symm.trans (e₁.trans e'))
  obtain ⟨_,_,_,_,p,_,_,_,_,_,q⟩ := r.entry (pair_domain u h).2
  obtain ⟨rfl,rfl⟩ := ordered_inj (M:=V) (p.symm.trans e)
  exact (map_at q d).symm.trans (map_at q d')


end IU13B2.Dyadic.InternalTree.Loom
