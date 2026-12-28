import IU13BClockRoot

namespace IU13B1.Clock
open IU13B1.Views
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

open IU13B1.Towers IU13B.ModelBT.Wadge.Safety
variable {B₀ V₀ J₀ μ₀ ξ η γ i₁ q₀ z₀ z₁ : M.obj}


variable {F₀ G₀ D₀ H₀ L₀ L N : M.obj}


theorem follows (c : M.Card κ) (u₀ : Ultra M κ μ) (wk : M.mem M.omega κ) (hx : M.mem X μ)
    (rt : Root M p) (rd : Readouts M D H U V) (ar : Arcs M D L R κ H)
    (su : M.sub u e) (sv : M.sub v e)
    (mf : M.Map f M.omega M.omega)
    (drop : ∀ i, M.mem i M.omega → ¬M.mem i e → M.mem (M.app f (M.succ i)) (M.app f i))
    (ra : Rising M a κ X) (al : Aligned M D κ x e u v h b)
    (val₀ : ∀ i, M.mem i M.omega → M.mem M.empty i →
      Reading M M.empty (M.app b i) (M.app a (M.app f i))) :
    Path M D L R p x b ∧ Tracks M H U V b e u v := by
  have init := begin_at rt al
  have each (j) (hj : M.mem j M.omega) :
      ∃ t, State M j x e u v (M.app b j) t := by
    obtain ⟨z,s,hz,_,eq,_⟩ := al.2 j hj
    exact ⟨s,z,hz,eq⟩
  have tk : Tracks M H U V b e u v := by
    intro j hj
    have sj := M.laws.infinity.1.2 _ hj
    obtain ⟨t,st⟩ := each _ sj
    exact rd.values _ _ _ _ _ _ _ hj st (al.1.2 _ sj).1 su sv
  refine ⟨⟨al.1,init,?_⟩,tk⟩
  intro i hi
  have si := M.laws.infinity.1.2 _ hi
  have low (j) (hj : M.mem j M.omega) := c.1.1 _ wk _ (mf.2 _ hj).1
  have tick : Tick M M.empty κ H (M.app b i) (M.app b (M.succ i)) := by
    refine ⟨_,u₀.sets _ hx _ (ra.1.2 _ (low _ si)).1,val₀ _ si (first_mem hi),?_⟩
    intro no t read
    by_cases zero : M.mem M.empty i
    · rw [exclusive read (val₀ _ hi zero)]
      exact ra.2 _ _ _ _ (ra.1.2 _ (low _ si)).2 (ra.1.2 _ (low _ hi)).2
        (drop _ hi (fun em => no ((tk _ hi).1.mp em)))
    rcases M.omega_ord.2.2 _ _ M.laws.infinity.1.1 hi with eq|lt|lt
    · rw [←eq,init] at read
      obtain ⟨_,_,rfl⟩ := rt
      obtain ⟨_,_,ee,em,_⟩ := read
      obtain ⟨rfl,rfl⟩ := ordered_inj (M := M) ee
      exact (M.laws.empty_spec _ em).elim
    · exact (zero lt).elim
    exact (M.laws.empty_spec _ lt).elim
  have r' := ar.next _ _ (al.1.2 _ hi).1 (al.1.2 _ si).1
  obtain ⟨s,hs⟩ := each i hi
  obtain ⟨t,ht⟩ := each _ si
  have cn : Connect M M.omega (M.app b i) (M.app b (M.succ i)) x i :=
    ⟨hi,_,e,u,v,s,t,rfl,hs,ht⟩
  by_cases ix : M.mem i x
  · exact .inl ⟨ix,r'.2.mpr ⟨tick,x,i,cn,ix⟩⟩
  exact .inr ⟨ix,r'.1.mpr ⟨tick,x,i,cn,ix⟩⟩

end IU13B1.Clock
