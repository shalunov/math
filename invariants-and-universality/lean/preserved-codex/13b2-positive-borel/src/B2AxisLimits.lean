import B2AxisWindows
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

variable {W₀ : V.obj → Prop}

theorem often.three (h : often V W₀) (r : V.mem i V.omega)
    (s : V.mem j V.omega) (t : V.mem k V.omega) :
    ∃ n, W₀ n ∧ V.mem i n ∧ V.mem j n ∧ V.mem k n := by
  obtain ⟨v,a,b,c⟩ := laterWindow r s
  obtain ⟨u,e,l,g⟩ := laterWindow a t
  obtain ⟨n,m,q,d⟩ := h _ e
  have z := V.omega_ord.2.1 _ m _ q
  have y := V.omega_ord.2.1 _ e _ l
  exact ⟨n,d,z _ (y _ b),z _ (y _ c),z _ g⟩

theorem sub_lookup (p : V.Map f V.omega κ) (s : V.sub g₁ f) (m : V.Map g₁ n γ)
    (v : V.mem i n) : V.atPair g₁ i (V.app f i) := by
  have e : V.atPair f i (V.app g₁ i) := s _ (m.2 _ v).2
  rw [map_at p e]
  exact (m.2 _ v).2

theorem often.well (h : often V W₀) (d : Grid V π) (p : V.Map f V.omega κ)
    (w : ∀ n, W₀ n → ∃ a g, takeBits V x n a ∧ V.Map g n κ ∧ V.sub g f ∧ wellWindow V π a g n) :
    relationWF V V.omega π x := by
  apply relationRank.sound p
  rintro i j r s ⟨k,t,b⟩
  obtain ⟨n,q,v,u,l⟩ := h.three r s (address_fields d b).2.2
  obtain ⟨a,g,y,m,c,e⟩ := w _ q
  exact e _ _ _ _ k (sub_lookup p c m v) (sub_lookup p c m u) l b ((y.within l).mpr t)

theorem often.stream (h : often V W₀) (d : Grid V π) (p : V.Map f V.omega κ)
    (w : ∀ n, W₀ n → ∃ a g, takeBits V x n a ∧ V.Map g n V.omega ∧ V.sub g f ∧ streamWindow V π a g n) :
    ¬relationWF V V.omega π x := by
  have m : V.Map f V.omega V.omega := by
    refine ⟨p.1,fun i j => ⟨?_,(p.2 _ j).2⟩⟩
    obtain ⟨n,_,r,c⟩ := h i j
    obtain ⟨_,_,_,b,s,_⟩ := w n c
    exact (pair_domain b (sub_lookup p s b r)).2
  intro z
  apply z.no_stream m
  intro i r
  have j := V.laws.infinity.1.2 _ r
  obtain ⟨k,l,e⟩ := d.total (m.2 _ r).1 (m.2 _ j).1
  obtain ⟨n,q,v,u,t⟩ := h.three r j l
  obtain ⟨a,g,y,b,c,b₀⟩ := w _ q
  exact ⟨k,(y.within t).mp (b₀ _ _ _ _ _ (sub_lookup p c b v)
    (sub_lookup p c b u) t (rightAfter.iff.mpr rfl) e),e⟩

end IU13B2.Dyadic.InternalTree.Loom
