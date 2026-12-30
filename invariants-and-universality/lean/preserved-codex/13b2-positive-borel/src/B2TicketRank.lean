import B2TicketData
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

theorem succ_ne_self' (V : ZFCModel.{0}) (b : V.obj) : V.succ b ≠ b ∧ V.succ (V.succ b) ≠ b := by
  have u := (V.mem_succ b b).mpr (.inr rfl)
  have v := (V.mem_succ (V.succ b) b).mpr (.inl u)
  exact ⟨fun e => not_self ((show V.mem b b by rwa [e] at u)),fun e => not_self ((show V.mem b b by rwa [e] at v))⟩

def patchRank (V : ZFCModel.{0}) (k b c d r t x y : V.obj) :=
  ((x = c ∨ x = d) → y = t) ∧ (x = b → y = r) ∧
  (x ≠ b → x ≠ c → x ≠ d → V.atPair k x y)

theorem patchRank.make (h : rootedAt V e i C b) (p : ticketProgram V P e k) :
    ∃ K, V.Map K V.omega V.omega ∧ (∀ x, V.mem x C → V.app K x = V.app k x) ∧
      V.app K b = V.app k i ∧ V.app K (V.succ b) = V.succ (V.app k i) ∧
      V.app K (V.succ (V.succ b)) = V.succ (V.app k i) := by
  have bw := h.finite
  have cw := V.laws.infinity.1.2 _ bw
  have dw := V.laws.infinity.1.2 _ cw
  have iw := (p.rank.2 _ (h.nat h.start)).1
  obtain ⟨d₁,d₂⟩ := succ_ne_self' V b
  obtain ⟨K,l⟩ := V.relate V.omega V.omega
    (push k (push b (push (V.succ b) (push (V.succ (V.succ b))
      (push (V.app k i) (V.env (V.succ (V.app k i))))))))
    (fun s => patchRank V (s 2) (s 3) (s 4) (s 5) (s 6) (s 7) (s 0) (s 1))
    (by unfold patchRank; sets16410)
  change V.Rel V.omega V.omega K
    (patchRank V k b (V.succ b) (V.succ (V.succ b)) (V.app k i) (V.succ (V.app k i))) at l
  obtain ⟨m,s⟩ := l.map (by
    intro x xw
    by_cases j : x = b
    · subst x
      exact ⟨_,iw,⟨fun u => (u.elim d₁.symm d₂.symm).elim,fun _ => rfl,
        fun g => (g rfl).elim⟩,fun _ _ t => t.2.1 rfl⟩
    by_cases u : x = V.succ b ∨ x = V.succ (V.succ b)
    · exact ⟨_,V.laws.infinity.1.2 _ iw,⟨fun _ => rfl,fun k => (j k).elim,
        fun _ q r => (u.elim q r).elim⟩,fun _ _ t => t.1 u⟩
    exact ⟨_,(p.rank.2 _ xw).1,⟨fun z => (u z).elim,fun z => (j z).elim,
      fun _ _ _ => (p.rank.2 _ xw).2⟩,
      fun _ _ t => (map_at p.rank (t.2.2 j (fun a => u (.inl a)) (fun a => u (.inr a)))).symm⟩)
  refine ⟨K,m,?_,(s _ bw).2.1 rfl,(s _ cw).1 (.inl rfl),(s _ dw).1 (.inr rfl)⟩
  intro x u
  obtain ⟨n₁,n₂,n₃⟩ := h.fresh u
  exact (map_at p.rank ((s _ (h.nat u)).2.2 n₁ n₂ n₃)).symm


end IU13B2.Dyadic.InternalTree.Loom
