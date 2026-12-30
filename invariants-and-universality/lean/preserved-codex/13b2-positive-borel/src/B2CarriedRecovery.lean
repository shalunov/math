import B2CarriedRule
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


theorem letterRequest.subterms
    (q : letterRequest V D (readKit G) c m ν p k n u v N χ z) (t₀ : V.isTrans D)
    (ow : V.mem V.omega D) :
    V.mem m D ∧ V.mem ν D ∧ V.mem p D ∧ V.mem k D ∧
      V.mem n D ∧ V.mem u D ∧ V.mem v D ∧ V.mem N D := by
  obtain ⟨w,_,e⟩ := q
  obtain ⟨_,d,_,x⟩ := e
  have m₀ := t₀ _ d _ x
  obtain ⟨⟨_,_,_,_,_,_,rfl,rfl,rfl,rfl⟩,nw,_,_,_,_,_,dx,_,_,au,_⟩ := w
  have split {x y} := @sharp_ambient_ordered_mem_fields V _ x y t₀
  obtain ⟨h,t⟩ := split m₀
  obtain ⟨r,y⟩ := split t
  obtain ⟨b,k₀⟩ := split r
  exact ⟨m₀,h,b,(split k₀).1,t₀ _ ow _ nw,(split (t₀ _ dx _ au)).2,(split k₀).2,y⟩

theorem resumesAt.decode
    (r : resumesAt V D (readKit G) X ξ K f j μ Y c b)
    (q : letterRequest V D (readKit G) c m ν p k n u v N χ z)
    (h : V.atPair Y b z) (lt : V.mem χ μ)
    (t₀ : V.isTrans D) (o : V.mem V.omega D) (a : V.mem Y D) (md : V.mem μ D) :
    reachedWord V D X ξ K f j m k u v := by
  obtain ⟨am,an,ap,ak,ai,au,av,aN⟩ := q.subterms t₀ o
  exact r m am ν an p ap k ak n ai u au v av N aN χ (t₀ _ md _ lt)
    z (sharp_ambient_ordered_mem_fields t₀ (t₀ _ a _ h)).2 lt h q

end IU13B2.Dyadic.InternalTree.Loom
