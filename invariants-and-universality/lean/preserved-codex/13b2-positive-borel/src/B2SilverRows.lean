import B2SilverFrame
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

def tupleRow (V : ZFCModel.{0}) (B m κ z a : V.obj) :=
  V.app a m = κ ∧ (∀ k, V.mem k m → V.app a k = V.app z k) ∧
    ∀ k, V.mem k V.omega → ¬V.mem k (V.succ m) → V.app a k = B

theorem tupleRow.make (h : capTuple V z m κ v) (o : V.mem m V.omega)
    (l : V.Map v (V.succ m) U) (u : V.mem B U) :
    ∃ a, V.Map a V.omega U ∧ tupleRow V B m κ z a := by
  obtain ⟨R,d⟩ := V.relate V.omega U (push v (push B (V.env (V.succ m))))
    (fun s => V.atPair (s 2) (s 0) (s 1) ∨ (¬V.mem (s 0) (s 4) ∧ s 1 = s 3)) (by int16410)
  change V.Rel V.omega U R (fun x y => V.atPair v x y ∨ (¬V.mem x (V.succ m) ∧ y = B)) at d
  obtain ⟨a,b,f₀⟩ := select d (fun k _ => by
    by_cases y : V.mem k (V.succ m)
    · exact ⟨_,(l.2 _ y).1,.inl (l.2 _ y).2⟩
    exact ⟨_,u,.inr ⟨y,rfl⟩⟩)
  have read (k) (e : V.mem k (V.succ m)) : V.app a k = V.app v k :=
    (f₀ k (V.omega_ord.1 _ (V.laws.infinity.1.2 _ o) _ e)).elim
      (fun t₀ => (map_at l t₀).symm) (fun q => (q.1 e).elim)
  exact ⟨a,b,(read m ((V.mem_succ _ _).mpr (.inr rfl))).trans h.1,
    fun _ e => (read _ ((V.mem_succ _ _).mpr (.inl e))).trans (h.2 _ e),
    fun k e x => (f₀ k e).elim (fun t₀ => (x (pair_domain l t₀).1).elim) And.right⟩

theorem capTuple.access (h : capTuple V z m κ v) (k : tupleRow V B m κ z a)
    (p₀ : V.mem n (V.succ m)) : V.app v n = V.app a n := by
  rcases (V.mem_succ _ _).mp p₀ with p|rfl
  · exact (h.2 _ p).trans (k.2.1 _ p).symm
  exact h.1.trans k.1.symm

theorem silverFrame.rows (h : silverFrame V B 𝒥₀ i κ χ j U O₀ C₀ E₀ S₀)
    (o : V.mem m V.omega) (l : risingTuple V m χ z) (u : risingTuple V m χ t₀) :
    ∃ a b, V.Map a V.omega U ∧ V.Map b V.omega U ∧
      tupleRow V B m κ z a ∧ tupleRow V B m κ t₀ b ∧
      ∀ c, V.mem c C₀ → (V.atPair S₀ c a ↔ V.atPair S₀ c b) := by
  obtain ⟨v,d,e⟩ := h.extend o l
  obtain ⟨w,f₀,g₀⟩ := h.extend o u
  obtain ⟨a,am,x⟩ := tupleRow.make d o e.1 h.mark
  obtain ⟨b,bm,y⟩ := tupleRow.make f₀ o g₀.1 h.mark
  have it := (sharp_actual_em_tail_sound h.tail).ord _ h.top
  refine ⟨a,b,am,bm,x,y,h.tuple i ⟨h.strip.anchor,it.1 _ h.high _ h.strip.above⟩ _
    (V.laws.infinity.1.2 _ o) _ _ e g₀ _ _ am bm ?_⟩
  intro k t
  by_cases q : V.mem k (V.succ m)
  · exact .inr ⟨k,q,d.access x q,f₀.access y q⟩
  exact .inl ⟨(x.2.2 k t q).trans (y.2.2 k t q).symm,.inl (x.2.2 k t q)⟩

end IU13B2.Dyadic.InternalTree.Loom
