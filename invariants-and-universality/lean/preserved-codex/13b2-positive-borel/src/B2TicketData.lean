import B2TicketPatch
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

variable {C : V.obj} {𝓖 : SharpTruthFrame V U B}

theorem patchAt.range (h : rootedAt V e i C b) (p : ticketProgram V P e k)
    (prod : V.Product V.omega V.omega P) (aw : V.mem a V.omega)
    (l : patchAt V e C b i a u x y) :
    V.mem u V.omega ∧ V.mem x V.omega ∧ V.mem y V.omega := by
  have bw := h.finite
  have cw := V.laws.infinity.1.2 _ bw
  have dw := V.laws.infinity.1.2 _ cw
  have iw := h.nat h.start
  rcases l with ⟨_,l⟩|⟨rfl,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩|⟨rfl,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩|⟨rfl,rfl,rfl⟩
  · exact sharp_tag_index_range prod p.data l
  · exact ⟨sharp_tag_natural V _,bw,aw⟩
  · exact ⟨sharp_tag_natural V _,bw,V.laws.infinity.1.1⟩
  · exact ⟨sharp_tag_natural V _,cw,bw⟩
  · exact ⟨sharp_tag_natural V _,cw,iw⟩
  exact ⟨sharp_tag_natural V _,dw,iw⟩

theorem patchAt.make (h : rootedAt V e i C b) (p : ticketProgram V P e k)
    (prod : V.Product V.omega V.omega P) (aw : V.mem a V.omega) :
    ∃ u, V.Map u V.omega (V.power P) ∧
      ∀ t x y, sharpTagAt V u t x y ↔ patchAt V e C b i a t x y := by
  obtain ⟨T,r⟩ := V.relate V.omega P
    (push e (push C (push b (push (V.succ b) (push (V.succ (V.succ b)) (push i (push a (push V.empty (push (sharpTag V 2) (push (sharpTag V 3) (push (sharpTag V 5) (push (sharpTag V 6) (V.env (sharpTag V 7))))))))))))))
    (fun s => ∃ x y, s 1 = V.ordered x y ∧ patchTags V (s 2) (s 3) (s 4) (s 5) (s 6) (s 7) (s 8) (s 9) (s 10) (s 11) (s 12) (s 13) (s 14) (s 0) x y)
    (by unfold patchTags sharpTagAt; sets16410)
  change V.Rel V.omega P T (fun t v => ∃ x y, v = V.ordered x y ∧ patchAt V e C b i a t x y) at r
  obtain ⟨u,m,f⟩ := sharp_old_padded_tables T V.omega P prod
  refine ⟨u,m,?_⟩
  intro t x y
  have j (l : V.mem t V.omega ∧ V.mem x V.omega ∧ V.mem y V.omega) :
      sharpTagAt V u t x y ↔ patchAt V e C b i a t x y := by
    rw [f _ _ _ l.1 l.2.1 l.2.2,sharpRecoveredTag,and_iff_right l.2.1]
    refine (r.2 _ _ l.1 ((product_entry prod x y).mpr l.2)).trans ⟨?_,fun d => ⟨x,y,rfl,d⟩⟩
    rintro ⟨x',y',eq,d⟩
    obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) eq
    exact d
  exact ⟨fun d => (j (sharp_tag_index_range prod m d)).mp d,
    fun d => (j (patchAt.range h p prod aw d)).mpr d⟩


end IU13B2.Dyadic.InternalTree.Loom
