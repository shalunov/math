import IU13BProjectionLeast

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


theorem critical (u : Ultra M κ μ) (k : M.mem M.omega κ) :
    ∃ f, Free M κ μ f ∧ ∀ g, Free M κ μ g → ¬ Earlier M μ g f := by
  obtain ⟨A,a,i,t⟩ := free_domain u
  by_contra e
  obtain ⟨_,z⟩ := M.relate A A (M.env μ) (fun s => Earlier M (s 2) (s 1) (s 0))
    (by unfold Earlier; int16410)
  change M.Rel _ _ _ (fun x y => Earlier M μ y x) at z
  obtain ⟨f,m,l⟩ := select z (by
    intro x hx
    by_contra h
    exact e ⟨x,(a _).mp hx,fun g b r => h ⟨g,(a _).mpr b,r⟩⟩)
  obtain ⟨g,d,w⟩ := M.iterate m t
  have next (n) (hn : M.mem n M.omega) :
      Earlier M μ (M.app g (M.succ n)) (M.app g n) := by
    obtain ⟨b,c⟩ := d.2 _ hn
    rw [map_at d (w.2 _ _ _ _ c (m.2 _ b).2 rfl)]
    exact l _ b
  obtain ⟨X,p,b⟩ := descends u k d next
  obtain ⟨x,hx,_⟩ := u.free _ p κ
  have steps := b x hx
  have maps (n) (h : M.mem n M.omega) := ((a _).mp (d.2 _ h).1).1
  obtain ⟨B,r⟩ := M.cut κ (push x (M.env g))
    (fun s => ∃ n v, M.atPair (s 2) n v ∧ M.atPair v (s 1) (s 0)) (by int16410)
  change ∀ y, M.mem y B ↔ M.mem y κ ∧ ∃ n v, M.atPair g n v ∧ M.atPair v x y at r
  have h := M.laws.infinity.1.1
  obtain ⟨c,v⟩ := (maps _ h).2 _ (u.sets _ p _ hx)
  obtain ⟨y,hy,h₀⟩ := M.laws.foundation B
    (nonempty_set ((r _).mpr ⟨c,_,_,(d.2 _ h).2,v⟩))
  obtain ⟨_,n,v,j,b₀⟩ := (r _).mp hy
  have hn := (pair_domain d j).1
  rw [←map_at d j] at b₀
  obtain ⟨v',y',c',t',b'⟩ := steps _ hn
  have l' := maps _ (M.laws.infinity.1.2 _ hn)
  rw [←map_at (maps n hn) t',map_at (maps n hn) b₀] at b'
  exact h₀ _ b' ((r _).mpr ⟨(pair_domain l' c').2,_,_,(d.2 _ (M.laws.infinity.1.2 _ hn)).2,c'⟩)

end IU13B1.Projection
