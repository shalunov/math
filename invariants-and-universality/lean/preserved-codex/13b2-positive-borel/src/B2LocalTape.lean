import B2TypeRepeat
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

/-- The first argument is the local ordinal, all the remaining slots
    come from one fixed bounded parameter stock. -/
def playTrial (V : ZFCModel.{0}) (o e U D i c z : V.obj) :=
  ∃ f, V.Map f o U ∧
    (V.atPair f e i ∧ ∀ n m y, V.mem n o → m = V.succ n → V.atPair z n y → V.atPair f m y) ∧
    V.atPair D c f

theorem playTrial.read (z' : V.Map z V.omega U)
    (a : V.Map f V.omega U) (p : sharpAssignmentPush V z f i) :
    playTrial V V.omega V.empty U D i c z ↔ V.atPair D c f := by
  refine ⟨?_,fun h => ⟨f,a,p,h⟩⟩
  rintro ⟨g,m,t,r⟩
  obtain rfl := sharp_assignment_push_unique z' a m p t
  exact r

def rankTape (V : ZFCModel.{0}) (o e K A i b T : V.obj) :=
  ∃ H U E D, CodeLevels V b H ∧ V.atPair H b U ∧ sharpEMTicketFrame V e U K E D ∧
    ∀ c, V.mem c K → ∀ z, V.mem z A →
      (V.atPair T c z ↔ playTrial V o e U D i c z)

theorem rankTape.definable (V : ZFCModel.{0}) (o e K A i b T : Nat) :
    V.D (fun s => rankTape V (s o) (s e) (s K) (s A) (s i) (s b) (s T)) := by
  unfold rankTape
  apply D.some
  apply D.some
  apply D.some
  apply D.some
  apply D.both
  · unfold CodeLevels IsNext
    sets16410
  apply D.both
  · sets16410
  apply D.both
  · obtain ⟨p,h⟩ := sharpEMUniform.uni_em_ticket_frame_def (e+4) 2 (K+4) 1 0
    exact ⟨p,h V⟩
  unfold playTrial
  sets16410


end IU13B2.Dyadic.InternalTree.Loom
