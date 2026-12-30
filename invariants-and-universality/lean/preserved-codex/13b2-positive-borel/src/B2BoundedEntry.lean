import B2UnreadRegion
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

theorem twiceUnion.left (h : V.mem (V.ordered a b) T) : V.mem a (twiceUnion V T) :=
  (V.laws.union_spec _ _).mpr ⟨V.pair a b,(V.laws.union_spec _ _).mpr
    ⟨_,h,(V.laws.pair_spec _ _ _).mpr (.inr rfl)⟩,(V.laws.pair_spec _ _ _).mpr (.inl rfl)⟩

def bitsCode (x n a : Nat) : SharpBoundedFormula :=
  (sharpBSub a n).and ((sharpBSub a x).and
    (.allMem n (.imp (.mem 0 (x+1)) (.mem 0 (a+1)))))

theorem bitsCode.sat (s : Nat → V.obj) (x n a : Nat) :
    (bitsCode x n a).sat V s ↔ takeBits V (s x) (s n) (s a) := by
  unfold bitsCode
  rw [SharpBoundedFormula.sat_and,SharpBoundedFormula.sat_and]
  change (V.sub (s a) (s n) ∧ V.sub (s a) (s x) ∧
    ∀ z, V.mem z (s n) → V.mem z (s x) → V.mem z (s a)) ↔ _
  exact ⟨fun ⟨u,v,g₀⟩ i => ⟨fun q => ⟨u _ q,v _ q⟩,fun w => g₀ _ w.1 w.2⟩,
    fun h => ⟨fun _ i => ((h _).mp i).1,fun _ i => ((h _).mp i).2,fun _ j k => (h _).mpr ⟨j,k⟩⟩⟩

def entryCode (T X Y Z x y n w : Nat) : SharpBoundedFormula :=
  .someMem T (.someMem (X+1) (.someMem (Y+2) (.someMem (Y+3) (.someMem (Z+4)
    ((sharpBOrdered 4 (n+5) 3).and ((sharpBOrdered 3 2 1).and
      ((sharpBOrdered 1 0 (w+5)).and ((bitsCode (x+5) (n+5) 2).and
        (bitsCode (y+5) (n+5) 0)))))))))

theorem entryCode.sat (s : Nat → V.obj) (T X Y Z x y n w : Nat)
    (l : s X = twiceUnion V (s T)) (m : s Y = twiceUnion V (s X))
    (k : s Z = twiceUnion V (s Y)) :
    (entryCode T X Y Z x y n w).sat V s ↔ sectionEntry V (s T) (s x) (s y) (s n) (s w) := by
  unfold entryCode
  simp only [SharpBoundedFormula.sat_someMem,SharpBoundedFormula.sat_and,
    sharp_bordered_sat,bitsCode.sat,push,k,m,l]
  constructor
  · rintro ⟨z,t,v,_,a,_,u,_,b,_,h,g₀,p,j,r⟩
    exact ⟨a,b,u,v,z,j,r,p,g₀,h,t⟩
  rintro ⟨a,b,u,v,z,j,r,rfl,rfl,rfl,t⟩
  have h := twiceUnion.right t
  have g₀ := twiceUnion.right h
  exact ⟨_,t,_,h,a,twiceUnion.left h,_,g₀,b,twiceUnion.left g₀,rfl,rfl,rfl,j,r⟩


end IU13B2.Dyadic.InternalTree.Loom
