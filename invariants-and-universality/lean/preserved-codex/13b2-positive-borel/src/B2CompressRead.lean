import B2CompressTransport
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



theorem smallDiagram.binary (d : smallDiagram V B U p)
    (l : transportGraph V p f i) (r : transportGraph V p q j)
    (c : ∀ a z, V.atPair f a z → V.mem z B) (e : ∀ a z, V.atPair q a z → V.mem z B)
    (flag : Bool) :
    ShortBinaryTest V f q X flag ↔ ShortBinaryTest V i j X flag := by
  have z (t : V.obj) : (∃ a b x y, V.atPair f a x ∧ V.atPair q b y ∧
      t = V.ordered a b ∧ testAt V flag x y) ↔
      ∃ a b x y, V.atPair i a x ∧ V.atPair j b y ∧
      t = V.ordered a b ∧ testAt V flag x y := by
    constructor
    · rintro ⟨a,b,x,y,m,n,h,k⟩
      have s' := (d.graph.2 _ (c _ _ m)).2
      have t' := (d.graph.2 _ (e _ _ n)).2
      exact ⟨_,_,_,_,(l _ _).mpr ⟨_,m,s'⟩,(r _ _).mpr ⟨_,n,t'⟩,h,
        (d.step (c _ _ m) (e _ _ n) s' t' flag).mpr k⟩
    rintro ⟨a,b,x,y,m,n,h,k⟩
    obtain ⟨u,p',g⟩ := (l _ _).mp m
    obtain ⟨v,q',w⟩ := (r _ _).mp n
    exact ⟨_,_,_,_,p',q',h,(d.step (c _ _ p') (e _ _ q') g w flag).mp k⟩
  exact ⟨fun w a => (w a).trans (z a),fun w a => (w a).trans (z a).symm⟩

def transportBound (V : ZFCModel.{0}) (B x : V.obj) :=
  ∀ f a, x = V.ordered f a → ∀ i z, V.atPair f i z → V.mem z B

theorem smallDiagram.read (d : smallDiagram V B U p) (l : transportCode V p x i)
    (r : transportCode V p y j) (c : transportBound V B x) (e : transportBound V B y)
    (F : V.obj) (flag : Bool) :
    ShortExtenderRead V F x y flag ↔ ShortExtenderRead V F i j flag := by
  obtain ⟨a,f,g,rfl,rfl,m⟩ := l
  obtain ⟨b,u,v,rfl,rfl,n⟩ := r
  have t := fun X => d.binary (X:=X) m n (c _ _ rfl) (e _ _ rfl) flag
  constructor
  · rintro ⟨_,_,_,_,X,L,s₁,s₂,test,h,k⟩
    obtain ⟨rfl,rfl⟩ := ordered_inj (M:=V) s₁
    obtain ⟨rfl,rfl⟩ := ordered_inj (M:=V) s₂
    exact ⟨_,_,_,_,_,_,rfl,rfl,(t X).mp test,h,k⟩
  rintro ⟨_,_,_,_,X,L,s₁,s₂,test,h,k⟩
  obtain ⟨rfl,rfl⟩ := ordered_inj (M:=V) s₁
  obtain ⟨rfl,rfl⟩ := ordered_inj (M:=V) s₂
  exact ⟨_,_,_,_,_,_,rfl,rfl,(t X).mpr test,h,k⟩


end IU13B2.Dyadic.InternalTree.Loom
