import B2OwnFormulaLarge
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


def deskSpan (V : ZFCModel.{0}) (A B i G : V.obj) :=
  ∀ y, V.mem y B → (∃ x, V.mem x A ∧ V.atPair i x y) ∨
    ∃ g t z, V.mem g A ∧ V.mem t G ∧ V.mem t B ∧ V.atPair i g z ∧
      V.atPair z t y ∧ ∀ b, V.atPair z t b → b = y

theorem deskSpan.form (V : ZFCModel.{0}) (a b i g : Nat) :
    V.D (fun s => deskSpan V (s a) (s b) (s i) (s g)) := by
  unfold deskSpan
  sets16410

theorem deskSpan.read (m : V.Map i X Y) :
    deskSpan V X Y i I ↔ NominalSpan V X Y i I := by
  constructor
  · intro h y w
    rcases h y w with ⟨x,v,e⟩|⟨g,t,z,u,v,d,e,a,b⟩
    · exact .inl ⟨_,v,map_at m e⟩
    exact .inr ⟨_,_,u,v,d,by rwa [map_at m e],by rwa [map_at m e]⟩
  intro h y w
  rcases h y w with ⟨x,v,rfl⟩|⟨g,t,u,v,d,a,b⟩
  · exact .inl ⟨_,v,(m.2 _ v).2⟩
  exact .inr ⟨_,_,_,u,v,d,(m.2 _ u).2,a,b⟩

def deskMember (V : ZFCModel.{0}) (E p q : V.obj) :=
  ∃ f g a c S B, p = V.ordered f a ∧ q = V.ordered g c ∧ ShortBinaryTest V f g S false ∧
    V.atPair E S B ∧ ∃ z, z = V.ordered a c ∧ V.mem z B

theorem deskMember.form (V : ZFCModel.{0}) (e p q : Nat) :
    V.D (fun s => deskMember V (s e) (s p) (s q)) := by
  unfold deskMember ShortBinaryTest
  simp only [testAt, Bool.false_eq_true, ite_false]
  sets16410

theorem deskMember.read : deskMember V E p q ↔ ShortExtenderRead V E p q false := by
  unfold deskMember ShortExtenderRead
  simp only [exists_eq_left]

end IU13B2.Dyadic.InternalTree.Loom
