import B2InnerRealization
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
variable {𝒥₀ : V.obj → Prop} {C₀ O₀ S₀ E₀ W₀ G₀ q₀ g₀ a₄ a₅ a₆ : V.obj}

variable {h k₀ t₄ η₁ η₂ t₅ G₁ : V.obj} {u' v' α' y' : N₀.obj}

variable {ℐ : V.obj → Prop} {Z₂ Z₃ Λ Γ : V.obj}

def underThreshold (V : ZFCModel.{0}) (ℐ : V.obj → Prop) (γ T x y A θ w : V.obj) :=
  ∃ G, ℐ G ∧ heightCover V γ T x y A θ G ∧ ∃ β, V.mem β θ ∧ V.atPair G w β

theorem SharpActualInnerZF.threshold (h : SharpActualInnerZF V ℐ)
    (g₀ : ℐ γ) (t₀ : ℐ T) (u : ℐ x) (v : ℐ y) (a : ℐ A) (k : V.sub (entryBank V T) A)
    (p : V.mem w A) (o : V.Ordinal θ) (l : leastHeight V V.omega γ T x y w α) :
    underThreshold V ℐ γ T x y A θ w ↔ V.mem α θ := by
  obtain ⟨B,δ,f,d,b,rfl⟩ := l.diagram
  constructor
  · rintro ⟨_,_,q,_,e,m⟩
    exact (ord_compare l.1.ord o).resolve_left
      (fun s' => q.lower o k d p b e m (s' _ e))
  intro j
  obtain ⟨G,c,z⟩ := h.maximum g₀ t₀ u v a (h.ordinals _ o)
  exact ⟨G,c,z.sound,_,j,z.includes o d p b j⟩

def thresholdEnv {D : Type} (o γ T X Y Z x y A θ w : D) : Nat → D :=
  push o (push γ (push T (push X (push Y (push Z (push x (push y (push A (push θ (fun _ => w))))))))))

def thresholdCode : SharpBoundedFormula :=
  (coverCode 1 2 3 4 5 6 7 8 9 10 0).and (.someMem 10 (sharpBAtPair 1 12 0))

def thresholdLanguage : Formula := sharpFEx thresholdCode.compile

theorem thresholdCode.read (s : Nat → V.obj) (p : s 0 = V.omega)
    (l : s 3 = twiceUnion V (s 2)) (m : s 4 = twiceUnion V (s 3))
    (k : s 5 = twiceUnion V (s 4)) :
    thresholdCode.sat V (push G s) ↔ heightCover V (s 1) (s 2) (s 6) (s 7) (s 8) (s 9) G ∧
      ∃ β, V.mem β (s 9) ∧ V.atPair G (s 10) β := by
  unfold thresholdCode
  rw [SharpBoundedFormula.sat_and,
    coverCode.sat (V := V) (push G s) 1 2 3 4 5 6 7 8 9 10 0 p l m k,
    SharpBoundedFormula.sat_someMem]
  simp only [sharp_bat_pair_sat,push]

theorem SharpActualInnerZF.threshold_sat (h : SharpActualInnerZF V ℐ)
    (sc : ∀ n, ℐ (s n)) (p : s 0 = V.omega)
    (l : s 3 = twiceUnion V (s 2)) (m : s 4 = twiceUnion V (s 3))
    (k : s 5 = twiceUnion V (s 4)) :
    sharpClassSat V.mem ℐ s thresholdLanguage ↔
      underThreshold V ℐ (s 1) (s 2) (s 6) (s 7) (s 8) (s 9) (s 10) := by
  unfold thresholdLanguage
  rw [sharp_sat_exist_class]
  exact exists_congr fun G => and_congr_right fun g' =>
    (thresholdCode.absolute ℐ h.transitive (push G s) (rowIn.push g' sc)).trans
      (thresholdCode.read s p l m k)


end IU13B2.Dyadic.InternalTree.Loom
