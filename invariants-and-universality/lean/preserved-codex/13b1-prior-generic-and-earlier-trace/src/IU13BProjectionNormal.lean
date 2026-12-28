import IU13BProjectionComplete

namespace IU13B1.Projection
open IU16410 IU16410.ZFCModel IU16410.CohenRealization
open IU13B.ModelBT IU13B.ModelBT.Wadge IU13B.ModelBT.Wadge.Projective
open IU13B.ModelBT.Wadge.Rank IU13B.ModelBT.Wadge.Rank.Height
variable {M : ZFCModel.{0}}
variable {X Y U V F H W I A B C E D P R S T J L Q Z : M.obj}
variable {d k r s t b x y a z i j n h e u v w f g p q α β δ κ μ : M.obj}
set_option maxHeartbeats 3000000

open IU13B1.Large IU13B1.Derived
variable {b₀ a₀ R₀ X₀ A₀ f₀ : M.obj}


theorem normalization (u : Ultra M κ μ) (o : M.mem M.omega κ) :
    ∃ U, Ultra M κ U ∧ Normal M κ U := by
  obtain ⟨f,w,minimal⟩ := critical u o
  obtain ⟨U,i⟩ := image_measure u w.1
  refine ⟨U,i.ultra u w,?_⟩
  intro A g h m reg
  obtain ⟨s,X,x,v⟩ := (i _).mp h
  obtain ⟨_,z⟩ := M.relate κ κ (push X (push f (M.env g)))
    (fun t => M.mem (t 0) (t 2) → ∃ a, M.atPair (t 3) (t 0) a ∧ M.atPair (t 4) a (t 1))
    (by int16410)
  change M.Rel κ κ _ (fun k y => M.mem k X → ∃ a, M.atPair f k a ∧ M.atPair g a y) at z
  obtain ⟨r,j,b⟩ := select z (by
    intro k l
    by_cases q : M.mem k X
    · obtain ⟨d,e⟩ := m.2 _ (v _ q)
      exact ⟨_,d,fun _ => ⟨_,(w.1.2 _ l).2,e⟩⟩
    exact ⟨k,l,fun n => (q n).elim⟩)
  have value (k) (l : M.mem k X) : M.atPair g (M.app f k) (M.app r k) := by
    obtain ⟨a,t,d⟩ := b _ (u.sets _ x _ l) l
    rwa [map_at w.1 t]
  have e : Earlier M μ r f := by
    refine ⟨X,x,?_⟩
    intro k l
    have q := u.sets _ x _ l
    refine ⟨_,_,(j.2 _ q).2,(w.1.2 _ q).2,?_⟩
    rw [←map_at m (value _ l)]
    exact reg _ (v _ l)
  have fixed : ∃ Y t, M.mem Y μ ∧ ∀ k, M.mem k Y → M.atPair r k t :=
    Classical.byContradiction fun n => minimal r ⟨j,n⟩ e
  obtain ⟨Y,t,y,c⟩ := fixed
  obtain ⟨a,t₀,_⟩ := u.free _ y κ
  obtain ⟨Z,p,d₀,d₁⟩ := u.inter X Y x y
  obtain ⟨B,l⟩ := M.cut A (push g (M.env t)) (fun p => M.atPair (p 1) (p 0) (p 2))
    (by int16410)
  change ∀ a, M.mem a B ↔ M.mem a A ∧ M.atPair g a t at l
  have sub : M.sub B A := fun _ b => ((l _).mp b).1
  refine ⟨t,B,(pair_domain j (c _ t₀)).2,(i _).mpr
    ⟨fun _ b => s _ (sub _ b),Z,p,?_⟩,sub,fun _ r => map_at m ((l _).mp r).2⟩
  intro k hk
  exact (l _).mpr ⟨v _ (d₀ _ hk),(map_at j (c _ (d₁ _ hk))) ▸ value k (d₀ _ hk)⟩

end IU13B1.Projection
