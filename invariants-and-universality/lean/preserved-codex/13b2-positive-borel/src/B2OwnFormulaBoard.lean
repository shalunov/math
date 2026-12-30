import B2OwnFormulaPrior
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



def deskBoard (V : ZFCModel.{0}) (o z P G n x y M J : V.obj) :=
  (∃ a b c d e, a = V.ordered M J ∧ b = V.ordered y a ∧ c = V.ordered x b ∧
    d = V.ordered n c ∧ e = V.ordered z d ∧ V.mem e G) ∧
    V.mem n o ∧ V.sub x n ∧ V.sub y n ∧ V.Map M n P ∧ V.Map J n P

theorem deskBoard.form (V : ZFCModel.{0}) (o z p g n x y a b : Nat) :
    V.D (fun s => deskBoard V (s o) (s z) (s p) (s g) (s n) (s x) (s y) (s a) (s b)) := by
  unfold deskBoard
  sets16410

def deskLimit (V : ZFCModel.{0}) (o z ρ d M n θ : V.obj) :=
  (n = z → θ = ρ) ∧ ∀ k, V.mem k o → n = V.succ k →
    ∃ x, V.atPair M k x ∧ V.atPair d x θ

theorem deskLimit.form (V : ZFCModel.{0}) (o z r d m n t : Nat) :
    V.D (fun s => deskLimit V (s o) (s z) (s r) (s d) (s m) (s n) (s t)) := by
  unfold deskLimit
  sets16410

theorem deskBoard.read : deskBoard V V.omega V.empty P G₁ n x y A B ↔ boardCore V P G₁ n x y A B := by
  constructor
  · rintro ⟨⟨_,_,_,_,_,rfl,rfl,rfl,rfl,rfl,a⟩,b,c,d,e,h⟩
    exact ⟨a,b,c,d,e,h⟩
  intro h
  exact ⟨⟨_,_,_,_,_,rfl,rfl,rfl,rfl,rfl,h.valid⟩,h.time,h.first,h.second,h.issues,h.answers⟩

theorem deskLimit.read (m : V.Map A n P) (u : V.Map d P Q) :
    deskLimit V V.omega V.empty ρ d A n θ ↔ lastLimit V ρ d A n θ := by
  unfold deskLimit lastLimit
  apply and_congr Iff.rfl
  constructor
  · intro h k w e
    obtain ⟨x,b,c⟩ := h _ w e
    rw [map_at m b,map_at u c]
  intro h k w e
  have a := m.2 k (e.symm ▸ at_top V k)
  exact ⟨_,a.2,by rw [←h _ w e]; exact (u.2 _ a.1).2⟩

end IU13B2.Dyadic.InternalTree.Loom
