import B2OwnFormulaLevels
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


def deskCofinal (V : ZFCModel.{0}) (d k : V.obj) :=
  ∃ f, V.Map f d k ∧ ∀ x, V.mem x k → ∃ i y,
    V.mem i d ∧ V.atPair f i y ∧ (x = y ∨ V.mem x y)

theorem deskCofinal.form (V : ZFCModel.{0}) (d k : Nat) :
    V.D (fun s => deskCofinal V (s d) (s k)) := by
  unfold deskCofinal
  sets16410

theorem deskCofinal.read :
    deskCofinal V d k ↔ ∃ f, V.Map f d k ∧
      ∀ x, V.mem x k → ∃ i, V.mem i d ∧ (x = V.app f i ∨ V.mem x (V.app f i)) := by
  constructor
  · rintro ⟨f,m,a⟩
    refine ⟨f,m,fun x h => ?_⟩
    obtain ⟨i,y,u,s,r⟩ := a x h
    exact ⟨_,u,by rwa [map_at m s]⟩
  rintro ⟨f,m,a⟩
  refine ⟨f,m,fun x h => ?_⟩
  obtain ⟨i,u,s⟩ := a x h
  exact ⟨_,_,u,(m.2 _ u).2,s⟩

def deskLarge (V : ZFCModel.{0}) (o k : V.obj) :=
  V.Card k ∧ V.mem o k ∧ (V.Card k ∧ deskCofinal V k k ∧
    ∀ d, V.mem d k → ¬deskCofinal V d k) ∧
  ∀ a, V.mem a k → ∃ P d, (∀ z, V.mem z P ↔ V.sub z a) ∧ V.mem d k ∧ V.AtMost P d

theorem deskLarge.form (V : ZFCModel.{0}) (o k : Nat) :
    V.D (fun s => deskLarge V (s o) (s k)) := by
  unfold deskLarge
  repeat' first | apply deskCard.form | apply deskCofinal.form | apply ZFCModel.D.atom | apply ZFCModel.D.sub | apply ZFCModel.D.iff | apply ZFCModel.D.atMost | apply ZFCModel.D.both | apply ZFCModel.D.neg | apply ZFCModel.D.imp | apply ZFCModel.D.some | apply ZFCModel.D.every

theorem deskLarge.read : deskLarge V V.omega k ↔ Inaccessible V k := by
  unfold deskLarge Inaccessible Sets.Cofinality
  simp only [deskCofinal.read]
  apply and_congr Iff.rfl
  apply and_congr Iff.rfl
  apply and_congr Iff.rfl
  refine forall_congr' fun a => imp_congr_right fun _ => ?_
  constructor
  · rintro ⟨P,d,v,h,m⟩
    have e : P = V.power a := V.laws.ext _ _ (fun z => (v z).trans (V.laws.power_spec _ _).symm)
    exact ⟨_,h,e ▸ m⟩
  rintro ⟨d,h,m⟩
  exact ⟨_,_,V.laws.power_spec _,h,m⟩

end IU13B2.Dyadic.InternalTree.Loom
