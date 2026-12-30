import B2OwnShiftFields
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


theorem wordBook.make (o : V.Ordinal κ) (s : V.sub J κ) (p : wordIndexed V κ W A) :
    ∃ U N Z F, wordBook V κ J W U N Z F A := by
  obtain ⟨U,d⟩ := wordCell.stock V κ W A
  obtain ⟨N,Z,F,m,l,k,e⟩ := wordCell.fields d
  have r (x) (u : V.mem x U) :
      risingTuple V (V.app N x) κ (V.app Z x) ∧
        wordOperation V κ W (V.app N x) (V.app F x) := by
    obtain ⟨n,z,f,⟨_,rfl,rfl⟩,_,a,_,b⟩ := (d _).mp u
    obtain ⟨r₀,r₁,r₂⟩ := e _ n z f u rfl
    rw [r₀,r₁,r₂]
    have q := wordOrdered.iff.mp a
    exact ⟨⟨q.map,q.order⟩,wordLive.iff.mp b⟩
  refine ⟨U,N,Z,F,⟨m,l,⟨_,k⟩,fun _ u => (r _ u).1,
    fun _ u _ t => (r _ u).2 _ (t.widen s)⟩,o,s,p,fun _ u => ⟨(k.2 _ u).1,(r _ u).2⟩,?_⟩
  intro n z f a b c g
  have y := (d (V.ordered n (V.ordered z f))).mpr
    ⟨n,z,f,⟨_,rfl,rfl⟩,a,wordOrdered.iff.mpr ⟨b.1,b.2⟩,c,wordLive.iff.mpr g⟩
  exact ⟨_,y,e _ n z f y rfl⟩

end IU13B2.Dyadic.InternalTree.Loom
