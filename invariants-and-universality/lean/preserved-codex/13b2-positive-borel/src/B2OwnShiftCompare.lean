import B2OwnShiftBoth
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


def wordBit (V : ZFCModel.{0}) (A e x z : V.obj) :=
  ∃ f g a b i j, V.mem f A ∧ V.mem g A ∧ V.atPair e f i ∧ V.atPair e g j ∧
    x = V.ordered i j ∧ V.atPair f z a ∧ V.atPair g z b ∧ V.mem a b

theorem wordBit.build (V : ZFCModel.{0}) (A e W P : V.obj) :
    ∃ D, V.Rel W P D (wordBit V A e) :=
  V.relate W P (push A (V.env e)) (fun s => wordBit V (s 2) (s 3) (s 0) (s 1))
    (by unfold wordBit; sets16410)

theorem wordBit.read (m : V.Map e A β) (i : V.InjOn e A)
    (l : V.mem f A) (r : V.mem F A) (u : wordOperation V κ W n f)
    (v : wordOperation V κ W n F) (t : risingTuple V n κ z) :
    wordBit V A e (V.ordered (V.app e f) (V.app e F)) z ↔ V.mem (V.app f z) (V.app F z) := by
  constructor
  · rintro ⟨p,q,a,b,x,y,c,d,g,h,k,l',r',w⟩
    obtain ⟨rfl,rfl⟩ := ordered_inj k
    have eq := i _ _ c l (map_at m g)
    have eq' := i _ _ d r (map_at m h)
    subst p q
    rwa [(u _ t).2.2 _ l',(v _ t).2.2 _ r']
  exact fun w => ⟨_,_,_,_,_,_,l,r,(m.2 _ l).2,(m.2 _ r).2,rfl,(u _ t).2.1,(v _ t).2.1,w⟩

end IU13B2.Dyadic.InternalTree.Loom
