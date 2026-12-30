import B2GroundFamily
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
variable {𝒥 : V.obj → Prop}
variable {p₀ : V.obj}
variable {w w' p q r₁ r₂ θ ζ₀ ζ₁ ζ₂ ω ℓ h₄ : V.obj}

def realizesPrefixes (M : Presentation O) (b H y : V.obj) :=
  real V y ∧ ∀ q i a, V.mem q H → V.mem i V.omega → fixesPrefix M b q i a →
    takeBits V y i a

theorem testFamily.sample [Countable V.obj] (l : testFamily M p Y b H) :
    ∃ y, realizesPrefixes M b H y := by
  obtain ⟨y,s₁⟩ := V.cut V.omega (push M.carrier (push M.edges (push b (V.env H))))
    (fun s => ∃ q i a, V.mem q (s 4) ∧ V.mem (s 0) i ∧ V.mem (s 0) a ∧
      prefixAt V (s 1) (s 2) (s 3) q i a)
    (by
      apply ZFCModel.D.some
      apply ZFCModel.D.some
      apply ZFCModel.D.some
      apply ZFCModel.D.both (ZFCModel.D.atom _ _ _)
      apply ZFCModel.D.both (ZFCModel.D.atom _ _ _)
      apply ZFCModel.D.both (ZFCModel.D.atom _ _ _)
      apply prefixAt.definable)
  change ∀ k, V.mem k y ↔ V.mem k V.omega ∧
    ∃ q i a, V.mem q H ∧ V.mem k i ∧ V.mem k a ∧ fixesPrefix M b q i a at s₁
  refine ⟨y,(V.laws.power_spec _ _).mpr (fun k t => ((s₁ _).mp t).1),?_⟩
  intro q i a c d e k
  constructor
  · intro t
    obtain ⟨_,g,u⟩ := generate O (l.valid _ c)
    have x := (fixesPrefix.truth M g).mpr ⟨_,u,e⟩
    have m := ((checkInclusion M g).mem k i).mp (x.asSub _
      (((checkInclusion M g).mem k a).mpr t))
    exact ⟨m,(s₁ _).mpr ⟨V.omega_ord.1 _ d _ m,q,i,a,c,m,t,e⟩⟩
  rintro ⟨z,w⟩
  obtain ⟨_,r,j,v,m,t,a₀,j₀⟩ := (s₁ k).mp w
  obtain ⟨s₂,_,r₁,r₂⟩ := l.directed _ _ c m
  obtain ⟨_,g,u⟩ := generate O r₁.1
  let ι := checkInclusion M g
  have w₁ := (fixesPrefix.truth M g).mpr ⟨_,u,e.down r₁⟩
  have w₂ := (fixesPrefix.truth M g).mpr ⟨_,u,j₀.down r₂⟩
  exact (ι.mem k a).mp ((w₁.within ((ι.mem k i).mpr z)).mpr
    ((w₂.within ((ι.mem k j).mpr t)).mp ((ι.mem k v).mpr a₀)))

theorem realizesPrefixes.window (h : realizesPrefixes M b H y) (g : Generic O S)
    (c : V.mem q H) (e : V.mem i V.omega) (d : fixesPrefix M b q i a) (l : q ∈ S) :
    MatchesWord (extension M g) (g.name b) (check M g y) (check M g i) := by
  have m := (fixesPrefix.truth M g).mpr ⟨_,l,d⟩
  have s₁ := (checked_slice (checkInclusion M g)).mpr (h.2 q i a c e d)
  exact fun _ u => (m.within u).symm.trans (s₁.within u)

end IU13B2.Dyadic.InternalTree.Loom
