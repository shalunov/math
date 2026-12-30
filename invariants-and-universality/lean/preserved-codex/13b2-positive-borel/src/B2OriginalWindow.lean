import B2CheckedWindow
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

theorem original_window (ι : Inclusion V N₀) (q : dropped V d) {d' : N₀.obj}
    (t : dropped N₀ d') (T U : V.obj) {x y : N₀.obj}
    (h : real N₀ x) (w : V.mem n V.omega) :
    ∃ a b, real V a ∧ real V b ∧ takeBits N₀ x (N₀.succ (ι.j n)) (ι.j a) ∧
      takeBits N₀ y (ι.j n) (ι.j b) ∧
      N₀.app (sectionLevels N₀ (ι.j T) y (N₀.app d' x)) (ι.j n) =
        ι.j (V.app (sectionLevels V T b (V.app d a)) n) ∧
      N₀.app (sectionLevels N₀ (ι.j U) x y) (ι.j n) =
        ι.j (V.app (sectionLevels V U a b) n) := by
  obtain ⟨a,r,c,u⟩ := windowWord ι x (V.laws.infinity.1.2 _ w)
  obtain ⟨b,s,e,v⟩ := windowWord ι y w
  rw [ι.succ] at c u
  have j := (rank_nat ι).mpr w
  refine ⟨a,b,r,s,c,e,?_,?_⟩
  · rw [t.section _ j h (real_image ι r) u v,q.image ι t r,levelImage ι _ _ _ w]
  exact (sameWindow _ j (fun _ l => u _ ((N₀.mem_succ _ _).mpr (.inl l))) v).trans
    (levelImage ι _ _ _ w)

theorem originalSign.trees_at_levels (h : originalSign V R) (s : V.sub V.omegaOne κ) :
    ∃ γ T U, builtSigns V R κ γ T U ∧
      (∀ x y, levelTree V γ (sectionLevels V T x y) ∧ levelTree V γ (sectionLevels V U x y)) ∧
      ∀ {N₀ : ZFCModel.{0}} (ι : Inclusion V N₀) x y,
        levelTree N₀ (ι.j γ) (sectionLevels N₀ (ι.j T) x y) ∧
        levelTree N₀ (ι.j γ) (sectionLevels N₀ (ι.j U) x y) := by
  obtain ⟨γ,T,U,p⟩ := h.signed.1.trees s
  refine ⟨γ,T,U,p,?_⟩
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,v,w⟩ := p
  exact ⟨fun x y => ⟨v.1.levels x y,w.1.levels x y⟩,
    fun {_} j x y => ⟨(v.1.image j).levels x y,(w.1.image j).levels x y⟩⟩

end IU13B2.Dyadic.InternalTree.Loom
