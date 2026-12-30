import B2OwnSurveyAppend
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


def surveyKey (V : ZFCModel.{0}) (c n m P Q : V.obj) :=
  V.ordered c (V.ordered n (V.ordered m (V.ordered P Q)))

def survey (V : ZFCModel.{0}) (w o R x z : V.obj) :=
  ∃ c n m P Q a j y x₁ x₂ x₃, x = V.ordered c x₁ ∧ x₁ = V.ordered n x₂ ∧
    x₂ = V.ordered m x₃ ∧ x₃ = V.ordered P Q ∧ maskRead V w o m n P Q z a ∧
    V.atPair z n j ∧ y = V.ordered c a ∧ V.atPair R y j

theorem survey.make (V : ZFCModel.{0}) (R W J : V.obj) :
    ∃ D, V.Rel W J D (survey V V.omega V.empty R) :=
  V.relate W J (push V.omega (push V.empty (V.env R)))
    (fun s => survey V (s 2) (s 3) (s 4) (s 0) (s 1)) (by unfold survey maskRead; sets16410)

theorem survey.read (p : maskRead V V.omega V.empty m n P Q z a)
    (u : V.Map z (V.succ n) J) (d : V.atPair z n j) :
    survey V V.omega V.empty R (surveyKey V c n m P Q) z ↔ V.atPair R (V.ordered c a) j := by
  constructor
  · rintro ⟨c',n',m',P',Q',a',j',_,_,_,_,h,rfl,rfl,rfl,w,e,rfl,v⟩
    unfold surveyKey at h
    obtain ⟨rfl,k1⟩ := ordered_inj h
    obtain ⟨rfl,k2⟩ := ordered_inj k1
    obtain ⟨rfl,k3⟩ := ordered_inj k2
    obtain ⟨rfl,rfl⟩ := ordered_inj k3
    rwa [w.unique p,(map_at u e).symm.trans (map_at u d)] at v
  intro f
  exact ⟨c,n,m,P,Q,a,j,_,_,_,_,rfl,rfl,rfl,rfl,p,d,rfl,f⟩

end IU13B2.Dyadic.InternalTree.Loom
