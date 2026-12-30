import B2KernelTrace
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



def alignedGraph (V : ZFCModel.{0}) (link : V.obj → V.obj → Prop) (f i : V.obj) :=
  (∀ a x, V.atPair f a x → ∃ y, V.atPair i a y ∧ link x y) ∧
  ∀ a y, V.atPair i a y → ∃ x, V.atPair f a x ∧ link x y

def alignedCode (V : ZFCModel.{0}) (link : V.obj → V.obj → Prop) (x y : V.obj) :=
  ∃ a f g, x = V.ordered f a ∧ y = V.ordered g a ∧ alignedGraph V link f g

theorem alignedCode.reverse {link : V.obj → V.obj → Prop} (a : alignedCode V link x y) :
    alignedCode V (fun j i => link i j) y x := by
  obtain ⟨_,_,_,rfl,rfl,r,s'⟩ := a
  exact ⟨_,_,_,rfl,rfl,s',r⟩

theorem alignedCode.read {l r : V.obj → V.obj → Prop} (u : alignedCode V l x i)
    (w : alignedCode V r y j)
    (a : ∀ b c d e, l b c → r d e → (V.mem b d ↔ V.mem c e)) (F : V.obj) :
    ShortExtenderRead V F x y false ↔ ShortExtenderRead V F i j false := by
  obtain ⟨s',f,g,rfl,rfl,fl,gl⟩ := u
  obtain ⟨t',p,q,rfl,rfl,pr,qr⟩ := w
  have eq (D) : ShortBinaryTest V f p D false ↔ ShortBinaryTest V g q D false := by
    have z (h : V.obj) : (∃ i k b d, V.atPair f i b ∧ V.atPair p k d ∧
        h = V.ordered i k ∧ testAt V false b d) ↔
        ∃ i k c e, V.atPair g i c ∧ V.atPair q k e ∧
        h = V.ordered i k ∧ testAt V false c e := by
      constructor
      · rintro ⟨i,k,b,d,b',d',h',m⟩
        obtain ⟨c,c',x'⟩ := fl _ _ b'
        obtain ⟨e,e',y'⟩ := pr _ _ d'
        exact ⟨_,_,_,_,c',e',h',(a _ _ _ _ x' y').mp m⟩
      rintro ⟨i,k,c,e,c',e',h',m⟩
      obtain ⟨b,b',x'⟩ := gl _ _ c'
      obtain ⟨d,d',y'⟩ := qr _ _ e'
      exact ⟨_,_,_,_,b',d',h',(a _ _ _ _ x' y').mpr m⟩
    exact ⟨fun t u => (t u).trans (z u),fun t u => (t u).trans (z u).symm⟩
  constructor
  · rintro ⟨_,_,_,_,X,L,s₁,s₂,test,h,k⟩
    obtain ⟨rfl,rfl⟩ := ordered_inj (M:=V) s₁
    obtain ⟨rfl,rfl⟩ := ordered_inj (M:=V) s₂
    exact ⟨_,_,_,_,_,_,rfl,rfl,(eq X).mp test,h,k⟩
  rintro ⟨_,_,_,_,X,L,s₁,s₂,test,h,k⟩
  obtain ⟨rfl,rfl⟩ := ordered_inj (M:=V) s₁
  obtain ⟨rfl,rfl⟩ := ordered_inj (M:=V) s₂
  exact ⟨_,_,_,_,_,_,rfl,rfl,(eq X).mpr test,h,k⟩


end IU13B2.Dyadic.InternalTree.Loom
