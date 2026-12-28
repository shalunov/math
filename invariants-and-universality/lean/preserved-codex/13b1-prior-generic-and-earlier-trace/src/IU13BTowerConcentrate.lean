import IU13BTowerUnion

namespace IU13B1.Towers
open IU16410 IU16410.ZFCModel IU16410.CohenRealization
open IU13B.ModelBT IU13B.ModelBT.Wadge IU13B.ModelBT.Wadge.Projective
open IU13B.ModelBT.Wadge.Rank IU13B.ModelBT.Wadge.Rank.Height
variable {M : ZFCModel.{0}}
variable {X Y U V F H W I A B C E D P R S T J L Q Z : M.obj}
variable {d k r s t b x y a z i j n h e u v w f g p q α β δ κ μ : M.obj}
set_option maxHeartbeats 3000000

open IU13B1.Large IU13B1.Derived
variable {b₀ a₀ R₀ X₀ A₀ f₀ : M.obj}

open IU13B1.Projection IU16410.ZFCModel.Bank13B2 IU13B2.Dyadic.Fragment
variable {m Z₀ R₁ X₁ g₀ t₀ Y₀ E₀ ν : M.obj}

open IU13B2.Dyadic.StemCode IU13B2.Dyadic.InternalTree
variable {π T₀ ρ s₀ i₀ k₀ p₀ : M.obj}


theorem Diagram.rising (o : M.Ordinal κ) (q : M.Map f A κ) (r : Diagram M d π ρ A f)
    (h : Rising M a κ X) (b : M.Map g A κ) (p : Change M a f g) :
    Diagram M d π ρ A g := by
  intro i j m₀ m₁
  obtain ⟨_,e,k⟩ := p _ _ (q.2 _ m₀).2
  obtain ⟨_,u₀,v₀⟩ := p _ _ (q.2 _ m₁).2
  rw [←r _ _ m₀ m₁,map_at b k,map_at b v₀]
  refine ⟨?_,fun y₀ => h.2 _ _ _ _ e u₀ y₀⟩
  intro z
  rcases o.2.2 _ _ (q.2 _ m₀).1 (q.2 _ m₁).1 with z₀|z₀|z₀
  · rw [z₀] at e
    rw [←map_at h.1 e,←map_at h.1 u₀] at z
    exact (not_self M _ z).elim
  · exact z₀
  have y₀ := h.2 _ _ _ _ u₀ e z₀
  exact (not_self M _ (o.2.1 _ (map_at b v₀ ▸ (b.2 _ m₁).1) _ z _ y₀)).elim

theorem Sequence.focus (a : Sequence M F d π ρ κ μ P S i ν)
    (o : M.Ordinal κ) (u₀ : Ultra M κ μ) (m₀ : M.Map d F M.omega)
    (p : M.Product F κ P) (h : Accept M F d π ρ x κ μ)
    (b : M.mem n M.omega) :
    ∃ R, M.mem R (M.app ν n) ∧ ∀ g, M.Map g (M.app i n) κ → M.mem g R →
      Face M i d π ρ κ n g := by
  obtain ⟨P',j',p',_,r⟩ := demands a.1 κ d x
  obtain ⟨f,q,c,_⟩ := h _ b _ (a.2.2 _ b).1 _ _ p' (r _ b)
  obtain ⟨R,y⟩ := M.cut (M.power P) (push d (push π (push ρ (M.env (M.app i n)))))
    (fun e => Reads M (e 1) (e 2) (e 3) (e 4) (e 0))
    (by unfold Reads Bit Address; int16410)
  change ∀ g, M.mem g R ↔ M.mem g (M.power P) ∧ Reads M d π ρ (M.app i n) g at y
  obtain ⟨X,j₀⟩ := u₀.nonempty
  refine ⟨R,((a.2.2 _ b).2 _).mpr ⟨(M.laws.power_spec _ _).mpr (fun _ j => ((y _).mp j).1),
    f,q,c,X,j₀,?_⟩,fun g e k => ⟨_,(a.1.2 _ b).2,e,((y _).mp k).2⟩⟩
  intro z g e t l
  have s₁ := (M.laws.power_spec _ _).mp (a.1.2 _ b).1
  refine (y _).mpr ⟨(M.laws.power_spec _ _).mpr ?_,(reads m₀ s₁ t).mpr (c.rising o q e t l)⟩
  intro y₀ v₀
  obtain ⟨i₀,u₁,rfl⟩ := t.1 _ v₀
  exact (p _).mpr ⟨_,_,s₁ _ u₁,(t.2 _ u₁).1,rfl⟩

end IU13B1.Towers
