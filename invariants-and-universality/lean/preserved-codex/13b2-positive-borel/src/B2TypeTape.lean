import B2TypeStock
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

variable {g₀ : V.obj}

def typeTrial (V : ZFCModel.{0}) (o e U D δ X β c z : V.obj) :=
  ∃ g h a, V.Map g o U ∧ V.Map h o U ∧ V.Map a o U ∧
    (V.atPair g e β ∧ ∀ n m y, V.mem n o → m = V.succ n → V.atPair z n y → V.atPair g m y) ∧
    (V.atPair h e δ ∧ ∀ n m y, V.mem n o → m = V.succ n → V.atPair g n y → V.atPair h m y) ∧
    (V.atPair a e X ∧ ∀ n m y, V.mem n o → m = V.succ n → V.atPair h n y → V.atPair a m y) ∧
    V.atPair D c a

def typeKey (V : ZFCModel.{0}) (o e W K U D δ X b : V.obj) :=
  ∃ β A c z, V.mem β δ ∧ V.atPair W β A ∧ V.mem c K ∧ V.Map z o A ∧
    (∃ v, v = V.ordered c z ∧ b = V.ordered β v) ∧ typeTrial V o e U D δ X β c z

theorem typeKey.cut (V : ZFCModel.{0}) (W K U D δ X : V.obj) :
    ∃ H, ∀ b, V.mem b H ↔ V.mem b (V.app W δ) ∧ typeKey V V.omega V.empty W K U D δ X b := by
  exact V.cut (V.app W δ)
    (push V.omega (push V.empty (push W (push K (push U (push D (push δ (V.env X))))))))
    (fun s => typeKey V (s 1) (s 2) (s 3) (s 4) (s 5) (s 6) (s 7) (s 8) (s 0))
    (by unfold typeKey typeTrial; sets16410)

theorem typeTrial.read (a : V.Map z V.omega U)
    (p : V.Map f V.omega U) (q : V.Map g₀ V.omega U) (t : V.Map N V.omega U)
    (r : sharpAssignmentPush V z f β) (s₁ : sharpAssignmentPush V f g₀ δ)
    (s₂ : sharpAssignmentPush V g₀ N X) :
    typeTrial V V.omega V.empty U D δ X β c z ↔ V.atPair D c N := by
  refine ⟨?_,fun v => ⟨f,g₀,N,p,q,t,r,s₁,s₂,v⟩⟩
  rintro ⟨_,_,_,p',q',t',r',s',s'',v⟩
  obtain rfl := sharp_assignment_push_unique a p p' r r'
  obtain rfl := sharp_assignment_push_unique p q q' s₁ s'
  obtain rfl := sharp_assignment_push_unique q t t' s₂ s''
  exact v

end IU13B2.Dyadic.InternalTree.Loom
