import B2InnerParameters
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

theorem marked_subset (x₀ : sharpLiteralConstructible V B X) (φ : SharpBoundedFormula)
    (sc : ∀ n, sharpLiteralConstructible V B (s n)) (h : V.sub Y X)
    (e : ∀ z, V.mem z X → (V.mem z Y ↔ φ.sat V (push z s))) :
    sharpLiteralConstructible V B Y := by
  obtain ⟨A,q,t⟩ := sharp_marked_separation V B X x₀ φ.compile s (fun _ _ => sc _)
  have eq : A = Y := by
    apply V.laws.ext
    intro z
    rw [t]
    have w (l : V.mem z X) := (sharp_sat_bounded (push z s) φ
      (rowIn.push (sharp_literal_constructible_transitive V B _ _ x₀ l) sc)).trans (e z l).symm
    exact ⟨fun u => (w u.1).mp u.2, fun v => ⟨h _ v,(w (h _ v)).mpr v⟩⟩
  exact eq ▸ q

theorem stripLetters.inside (B : V.obj) (h : stripLetters V κ γ A D) (o : V.Ordinal κ) :
    sharpLiteralConstructible V B γ ∧ sharpLiteralConstructible V B A ∧
      sharpLiteralConstructible V B D := by
  have c := marked_alphabet B o h.product
  have k := sharp_literal_constructible_all_ordinals V B o
  have m := sharp_literal_constructible_all_ordinals V B V.omega_ord
  have n := V.laws.infinity.1.2 _ V.laws.infinity.1.1
  have p := sharp_literal_constructible_transitive V B _ _ m n
  refine ⟨c,?_,?_⟩
  · apply marked_subset (s := push κ (V.env V.one)) c
      (.someMem 1 (sharpBOrdered 1 3 0)) (rowIn.push k (fun _ => p))
    · intro z i
      obtain ⟨a,v,rfl⟩ := (h.flag z).mp i
      exact (product_entry h.product _ _).mpr ⟨n,v⟩
    intro z _
    rw [h.flag,SharpBoundedFormula.sat_someMem]
    simp only [sharp_bordered_sat,push]
    rfl
  obtain ⟨Y,y,d⟩ := sharp_marked_actual_product c k
  apply marked_subset (s := push γ (push κ (V.env V.omega))) y
    (.someMem 1 (.someMem 3 (.someMem 5 ((sharpBOrdered 3 2 1).and (sharpBOrdered 2 0 1)))))
    (rowIn.push c (rowIn.push k (fun _ => m)))
  · intro z i
    obtain ⟨a,v,rfl⟩ := h.value.1 _ i
    exact (product_entry d _ _).mpr ⟨v,(h.value.2 _ v).1⟩
  intro z _
  simp only [SharpBoundedFormula.sat_someMem,SharpBoundedFormula.sat_and,sharp_bordered_sat,push]
  constructor
  · intro v
    obtain ⟨a,i,rfl⟩ := h.value.1 _ v
    obtain ⟨n',x',u,w,rfl⟩ := (h.product _).mp i
    rw [map_at h.value (h.digit _ _ u w)]
    exact ⟨_,i,_,w,n',u,rfl,rfl⟩
  rintro ⟨_,_,_,w,n',u,rfl,rfl⟩
  exact h.digit _ _ u w


end IU13B2.Dyadic.InternalTree.Loom
