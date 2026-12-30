import B2LevelStock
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

def rankMask : SharpBoundedFormula :=
  .someMem 1 (.someMem 15 (.someMem 16 (.someMem 19 (.someMem 22 (.someMem 22
    ((sharpBOrdered 6 5 1).and ((sharpBOrdered 1 4 0).and ((sharpBOrdered 0 3 2).and
    (levelCode 7 8 9 10 11 12 13 14 15 16 17 18 19 20 21 5 4 3 2)))))))))

theorem rankMask.sat (s : Nat → V.obj) (ω : s 1 = V.omega)
    (px : s 11 = twiceUnion V (s 4)) (ky : s 12 = twiceUnion V (s 7))
    (kz : s 13 = twiceUnion V (s 12))
    (h : levelStock V (s 6) (s 5) (s 14) (s 15) (s 16) (s 17) (s 18)) :
    rankMask.sat V s ↔ ∃ n x y w, s 0 = taggedWord V n x y w ∧
      atLevelOn V (s 1) (s 2) (s 3) (s 4) (s 5) (s 6) (s 7) (s 8) (s 9) (s 10) n x y w := by
  have cw : ∀ j, V.mem j (s 1) → ∀ b, V.sub b j → V.mem b (s 14) := ω.symm ▸ h.bits
  have fw : ∀ j, V.mem j (s 1) → ∀ f, V.Map f j (s 6) → V.mem f (s 15) := ω.symm ▸ h.ranks
  have l (n x y w b c : V.obj) := levelCode.sat (V := V)
    (push c (push b (push w (push y (push x (push n s)))))) 7 8 9 10 11 12 13 14 15 16 17 18 19 20 21 5 4 3 2
      px ky kz cw fw
  simp only [rankMask,SharpBoundedFormula.sat_someMem,SharpBoundedFormula.sat_and,sharp_bordered_sat,push]
  constructor
  · rintro ⟨n,_,x,_,y,_,w,_,b,_,c,_,e,rfl,rfl,t⟩
    exact ⟨n,x,y,w,e,(l n x y w _ _).mp t⟩
  rintro ⟨n,x,y,w,e,t⟩
  have xn := cw _ t.1 x t.2.1
  have yn := cw _ t.1 y t.2.2.1
  have wn := h.tapes n (ω ▸ t.1) w t.2.2.2.1
  have cn := (product_entry h.right _ _).mpr ⟨yn,wn⟩
  have bn := (product_entry h.left _ _).mpr ⟨xn,cn⟩
  exact ⟨n,t.1,x,xn,y,yn,w,wn,_,bn,_,cn,e,rfl,rfl,(l n x y w _ _).mpr t⟩


end IU13B2.Dyadic.InternalTree.Loom
