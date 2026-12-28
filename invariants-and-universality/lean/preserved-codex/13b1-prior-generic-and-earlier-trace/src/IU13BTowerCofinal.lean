import IU13BTowerRun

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


variable (l : Levels M i d π ρ κ P T E) (c : Branch M T E b)
include l c

theorem Levels.high (hx : M.mem x M.omega) (e : M.app b x = M.ordered n f) : M.sub x n := by
  let Z := fun a : Nat → M.obj => ∀ z n f, M.atPair (a 1) (a 0) z →
    z = M.ordered n f → M.sub (a 0) n
  have z : M.D Z := by unfold Z; sets16410
  refine M.induct (M.env b) Z z (fun _ _ _ _ _ _ v => (M.laws.empty_spec _ v).elim) ?_
    x hx _ n f (c.1.2 _ hx).2 e
  intro a ha p r s t hj eq
  change M.atPair b (M.succ a) r at hj
  obtain ⟨q,w,_,_,j₀,rfl,j₁,_,_,_⟩ := l.step c ha
  obtain ⟨rfl,rfl⟩ := ordered_inj (M := M) (j₁.symm.trans ((map_at c.1 hj).trans eq))
  have u₀ : M.sub a q := p _ _ _ (c.1.2 _ ha).2 j₀
  have v₀ := (l.point (j₀ ▸ (c.1.2 _ ha).1)).1
  change M.sub (M.succ a) (M.succ q)
  rcases M.omega_ord.2.2 _ _ ha v₀ with rfl|k|k
  · exact fun _ k => k
  · exact down (IU13B2.Dyadic.InternalTree.join v₀ k)
      (fun _ t₁ => (M.mem_succ _ _).mpr (.inl t₁))
  exact (not_self M _ (u₀ _ k)).elim

theorem Levels.here (hx : M.mem x M.omega) (e : M.app b x = M.ordered n f) :
    M.mem n M.omega ∧ Face M i d π ρ κ n f := by
  obtain ⟨_,_,_,_,eq,_,_,r,_,_⟩ := l.step c hx
  obtain ⟨rfl,rfl⟩ := ordered_inj (M := M) (eq.symm.trans e)
  exact ⟨(l.point (e ▸ (c.1.2 _ hx).1)).1,r⟩

theorem Levels.cover (v : Sequence M F d π ρ κ μ P S i ν)
    (m₀ : M.Map d F M.omega) (hx : M.mem x F) (hy : M.mem y F) :
    ∃ a n h, M.mem a M.omega ∧ M.app b a = M.ordered n h ∧ M.mem x (M.app i n) ∧
      M.mem y (M.app i n) := by
  obtain ⟨a,ha,j₀⟩ := pair_index m₀ hx hy
  obtain ⟨n,h,_,_,eq,_⟩ := l.step c ha
  have sub := l.high c ha eq
  have t₁ := (v.2.2 _ (l.here c ha eq).1).1
  have t₂ := (v.2.2 _ ha).1
  have inc (j) (k : M.mem j (M.app i a)) : M.mem j (M.app i n) :=
    (t₁ _).mpr ⟨((t₂ _).mp k).1,_,(m₀.2 _ ((t₂ _).mp k).1).2,sub _ (front t₂ m₀ k)⟩
  exact ⟨a,n,h,ha,eq,inc _ (j₀ _ t₂).1,inc _ (j₀ _ t₂).2⟩

end IU13B1.Towers
