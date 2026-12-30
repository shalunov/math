import B2GapChallenge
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

variable {i j n d e y₀ y₁ D₀ D₁ J δ : V.obj} {r : Bool}
variable {I E G σ μ ℬ ℛ χ Z₀ Δ : V.obj}
open IU13B1.Large
variable {κ ξ₀ ν₀ Y₀ Z₁ D₂ R₀ J₀ P₀ e₀ : V.obj}
variable {N₀ : ZFCModel.{0}} {ι : Inclusion V N₀} {s₀ : N₀.obj}
variable {m z a₀ b₀ u₀ v₀ w₀ f₀ t₀ r₀ : V.obj}
open SyntaxAll
variable {f₁ f₂ g₁ g₂ n₁ n₂ a₁ a₂ b₁ b₂ m₁ m₂ p₁ p₂ : V.obj}
open IU13B.ModelBT.Wadge IU13B.ModelBT.Wadge.Rank.Height
variable {t₁ t₂ t₃ b₃ a₃ h₀ h₁ h₂ h₃ z₀ z₁ z₂ z₃ e₁ e₂ i₁ i₂ : V.obj}
open IU13B1.NativeProjection
variable {p₀' p₁' w₁ w₂ : V.obj}

variable {W₁ W₂ : ZFCModel.{0}} {η : Inclusion N₀ W₁}

def nameComparison (M : Presentation O) (π d K L B β T : V.obj) (J : V.obj → Prop) :=
  searchPacket M π d K L B β T ∧
  forcingTail V (sharpLiteralConstructible V B) J (fun x => x = B) β ∧
  ∀ {S : Set V.obj} (g : Generic O S),
    let E := extension M g
    let I := sharpMarkedGenericImage M g B
    let j := check M g
    SharpActualInnerZF E I ∧ seesSearch E I (j π) (j d) (j K) (j L) ∧
    ∀ z, E.Ordinal z → ∃ k, V.Ordinal k ∧
      forcingTail E I (checkedTail M g J k) (packetValue M g T) z ∧
      ∀ i, checkedTail M g J k i → ∃ U, imageCut E I (packetValue M g T) i U ∧
        (∀ Par, codedCut E I U Par) ∧
        seesSearch E (fun x => E.mem x U) (j π) (j d) (j K) (j L)

theorem allLiteralTails.before_filter (h : allLiteralTails V) (M : Presentation O)
    (π d K L : V.obj) : ∃ B β T J, nameComparison M π d K L B β T J := by
  obtain ⟨B,β,T,p⟩ := searchPacket.obtain M π d K L
  obtain ⟨_,_,_,_,_,_,_,_,t⟩ := p.mark
  obtain ⟨J,r⟩ := h B β t.addresses.ord t.bounded
  refine ⟨B,β,T,J,p,r,fun {_} g =>
    ⟨t.inner g,(p.allNames g).mono (fun _ w => t.inside w),fun z e => ?_⟩⟩
  obtain ⟨k,o,n⟩ := r.liftAgain t g e
  refine ⟨k,o,n,fun i j => ?_⟩
  obtain ⟨U,c,m⟩ := n.cuts _ j
  exact ⟨U,c,m,(p.allNames g).mono c.2.1⟩

def bothRefuted (V : ZFCModel.{0}) (I : V.obj → Prop) (π d K L x y : V.obj) :=
  I x ∧ I y ∧ real V x ∧ real V y ∧
    refuteSign V I π d K x y ∧ refuteSign V I π d L x y

theorem uniformSigns.missing (h : uniformSigns M R γ T U π d K L) (g : Generic O S)
    {I : (extension M g).obj → Prop}
    (v : seesSearch (extension M g) I (check M g π) (check M g d) (check M g K) (check M g L))
    {x y : (extension M g).obj} :
    freshGap (checkInclusion M g) γ T U x y ↔
      bothRefuted (extension M g) I (check M g π) (check M g d) (check M g K) (check M g L) x y := by
  obtain ⟨p,q⟩ := h.2.2.2.2 g
  constructor
  · rintro ⟨a,b,_,m,l⟩
    exact ⟨v.2.2.2.2.2.1 _ a,v.2.2.2.2.2.1 _ b,a,b,
      v.refutes.mpr (mt (p _ _ a b).mpr m),v.refutes.mpr (mt (q _ _ a b).mpr l)⟩
  rintro ⟨_,_,a,b,c,e⟩
  exact h.1.gap _ a b (mt (p _ _ a b).mp (v.refutes.mp c)) (mt (q _ _ a b).mp (v.refutes.mp e))

end IU13B2.Dyadic.InternalTree.Loom
