import B2SilverBlock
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

structure silverFrame (V : ZFCModel.{0}) (B : V.obj) (J : V.obj → Prop)
    (i κ χ j U O₀ C₀ E₀ S₀ : V.obj) : Prop where
  tail : sharpEMTailTest V B J
  strip : silverStrip V J i κ χ
  top : J j
  high : V.mem κ j
  cut : sharpEMCutFrame V B j U O₀ C₀ E₀ S₀
  mark : V.mem B U
  segment : V.sub j U
  elementary : classElementary V.mem (fun z => V.mem z U) (sharpLiteralConstructible V B)
  tuple : sharpEMFrameGood V B U C₀ S₀ (fun x => J x ∧ V.mem x j)

theorem silverFrame.make (t : sharpEMTailTest V B 𝒥₀) (s₁ : silverStrip V 𝒥₀ i κ χ) :
    ∃ j U O₀ C₀ E₀ S₀, silverFrame V B 𝒥₀ i κ χ j U O₀ C₀ E₀ S₀ := by
  have g := sharp_actual_em_tail_sound t
  obtain ⟨j,v,d⟩ := silverAbove t (g.ord _ s₁.cap)
  obtain ⟨α,_,z,q⟩ := t.1
  obtain ⟨a,l,_⟩ := q _ v
  obtain ⟨U,u,e⟩ := g.cuts _ v (g.limits _ v) (fun _ h => a.1 _ l _ (z _ h))
  obtain ⟨_,y,b,_⟩ := sharp_actual_em_history_mark z a l u
  obtain ⟨O₀,C₀,E₀,S₀,m,_⟩ := sharp_actual_em_cut_frame a u
  exact ⟨_,_,_,_,_,_,t,s₁,v,d,m,y,b,e,t.2.2.2 _ v _ _ _ _ _ m⟩

def capTuple (V : ZFCModel.{0}) (z m κ v : V.obj) :=
  V.app v m = κ ∧ ∀ a, V.mem a m → V.app v a = V.app z a

theorem silverFrame.extend (h : silverFrame V B 𝒥₀ i κ χ j U O₀ C₀ E₀ S₀)
    (m₀ : V.mem m V.omega) (a : risingTuple V m χ z) :
    ∃ v, capTuple V z m κ v ∧ sharpEMFrameLater V U (fun x => 𝒥₀ x ∧ V.mem x j) i (V.succ m) v := by
  have g := sharp_actual_em_tail_sound h.tail
  have tj := (g.ord _ h.top).1 _ h.high
  obtain ⟨R,d⟩ := V.relate (V.succ m) U (push m (push κ (V.env z)))
    (fun s => (s 0 = s 2 ∧ s 1 = s 3) ∨ V.atPair (s 4) (s 0) (s 1)) (by int16410)
  change V.Rel (V.succ m) U R (fun k l => (k = m ∧ l = κ) ∨ V.atPair z k l) at d
  obtain ⟨v,l,r⟩ := select d (fun k s₁ => by
    rcases (V.mem_succ _ _).mp s₁ with u|rfl
    · exact ⟨_,h.segment _ (tj _ (h.strip.strip.1 _ (a.1.2 _ u).1)),.inr (a.1.2 _ u).2⟩
    exact ⟨_,h.segment _ h.high,.inl ⟨rfl,rfl⟩⟩)
  have sub : V.sub m (V.succ m) := fun _ y => (V.mem_succ _ _).mpr (.inl y)
  have cap : V.app v m = κ :=
    (r m ((V.mem_succ _ _).mpr (.inr rfl))).elim And.right
      (fun s₁ => (not_self (pair_domain a.1 s₁).1).elim)
  have eq (k) (p₀ : V.mem k m) : V.app v k = V.app z k :=
    (r k (sub _ p₀)).elim (fun s₁ => (not_self (show V.mem m m from s₁.1 ▸ p₀)).elim)
      (fun s₁ => (map_at a.1 s₁).symm)
  have ne (x) (t : V.mem i x) (r₀ : V.mem x i) :=
    not_self ((g.ord _ h.strip.anchor).1 _ r₀ _ t)
  refine ⟨v,⟨cap,eq⟩,l,?_,?_⟩
  · intro k kw
    rcases (V.mem_succ _ _).mp kw with u|rfl
    · rw [eq _ u]
      have v₀ := (a.1.2 _ u).1
      have y := h.strip.points _ v₀
      exact ⟨⟨y.1,tj _ (h.strip.strip.1 _ v₀)⟩,ne _ y.2⟩
    rw [cap]
    exact ⟨⟨h.strip.cap,h.high⟩,ne _ h.strip.above⟩
  intro k b _ b₀ kb
  rcases (V.mem_succ _ _).mp b₀ with y|rfl
  · have u := (ord_mem V.omega_ord m₀).1 _ y _ kb
    rw [eq _ u,eq _ y]
    exact a.2 _ _ u y kb
  rw [eq _ kb,cap]
  exact h.strip.strip.1 _ (a.1.2 _ kb).1

end IU13B2.Dyadic.InternalTree.Loom
