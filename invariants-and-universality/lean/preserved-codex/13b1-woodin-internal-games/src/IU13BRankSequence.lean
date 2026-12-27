import IU13BRankSelection

/-! An actual internal sequence with strictly increasing ranks and
distinct first coordinates. The rank bound here applies to all nodes
of all trees in each vertical inverse image. -/
namespace IU13B.ModelBT.Wadge.Rank
open IU16410 IU16410.ZFCModel IU13B.ModelBT.Line.Lz
universe u
variable {M : ZFCModel.{u}}
variable {F d W P t b a e s n i j k x y f g h u v α β γ : M.obj}
variable {A B C D E H I J K L R S T U V X Y Z : M.obj}
namespace Height
variable {G O Q r l p z : M.obj}
open IU13B.ModelBT.Line.Intervals
variable {c : M.obj}

/-- The values in a simultaneous rank table agree with any independent
intrinsic height certificates. -/
theorem table_at (tab : ranks M A d β J v)
    (exactness : ∀ x s, M.mem x A → present M d x s → exactHeight M M.omega d x s (value M v x s))
    (a : M.mem α M.omegaOne) (b : M.mem β M.omegaOne) (hx : M.mem x A)
    (h : exactHeight M M.omega d x s α) :
    value M v x s = α ∧ M.mem α β := by
  have p := h.1.node
  have l : M.mem (value M v x s) β := (tab.map.2 _ ((tab.domain _).mpr ⟨x,s,hx,p,rfl⟩)).1
  have k := (exactness _ _ hx p).unique ((first M).1.1.1 _ b _ l) a h
  exact ⟨k,k ▸ l⟩

theorem borel_ceiling (w : words M F) (m : M.Map d F M.omega) (inj : M.InjOn d F)
    (wf : WF M F d W) (top : ∀ U, M.mem U t ↔ CantorOpen M U)
    (B : Generated M (M.power M.omega) t b) (a : M.mem A b) (sub : M.sub A W) :
    ∃ β, M.mem β M.omegaOne ∧ ∀ x s α, M.mem x A → M.mem α M.omegaOne →
      exactHeight M M.omega d x s α → M.mem α β := by
  obtain ⟨β,_,_,l,_,k,z⟩ := borel_ranks w m inj wf top B a sub
  exact ⟨β,l,fun x s α hx hα h => (table_at k z hα l hx h).2⟩

theorem analytic_ceiling (w : words M F) (m : M.Map d F M.omega) (inj : M.InjOn d F)
    (wf : WF M F d W) (a : analyticSet M A) (sub : M.sub A W) :
    ∃ β, M.mem β M.omegaOne ∧ ∀ x s α, M.mem x A → M.mem α M.omegaOne →
      exactHeight M M.omega d x s α → M.mem α β := by
  obtain ⟨β,_,_,l,_,k,z⟩ := analytic_ranks w m inj wf a sub
  exact ⟨β,l,fun x s α hx hα h => (table_at k z hα l hx h).2⟩

structure sequence (M : ZFCModel.{u}) (d W X u v T G f g : M.obj) : Prop where
  codes : M.Map T M.omegaOne (M.power M.omega)
  wf : ∀ α, M.mem α M.omegaOne → M.mem (M.app T α) W
  index : increasing M G
  height : ∀ α, M.mem α M.omegaOne → exactHeight M M.omega d (M.app T α) M.empty (M.app G α)
  left : M.Map f M.omegaOne X
  right : M.Map g M.omegaOne X
  fst : ∀ α, M.mem α M.omegaOne → M.app f α = M.app u (M.app T α)
  snd : ∀ α, M.mem α M.omegaOne → M.app g α = M.app v (M.app T α)
  distinct : M.InjOn f M.omegaOne

theorem ranked_sequence (w : words M F) (m : M.Map d F M.omega) (inj : M.InjOn d F)
    (wf : WF M F d W) (top : ∀ U, M.mem U t ↔ CantorOpen M U)
    (space : Hausdorff M X r) (C : Generated M X r c) (s : Sections M X c A)
    (p : Cont M (M.power M.omega) t X r u) (q : Cont M (M.power M.omega) t X r v)
    (eq : matchesAt M W A u v) :
    ∃ T G f g, sequence M d W X u v T G f g := by
  obtain ⟨b,B⟩ := generated M (fun _ h => ((top _).mp h).1)
  obtain ⟨E,H,k⟩ := codes m
  obtain ⟨f,hf,l⟩ := compose_map k.reals p.1
  have small : fibers M X f := by
    intro y hy D a j
    obtain ⟨S,hS,t,z⟩ := section_event top B space C s p q eq hy
    obtain ⟨β,hβ,o⟩ := borel_ceiling w m inj wf top B hS t
    refine trans (sub_bound ?_) (below_one hβ)
    intro α hα
    have h := a _ hα
    exact o _ _ _ (z _ (k.reals.2 _ h).1 (k.member m inj wf h)
      ((l _ h).symm.trans (j _ hα))) h (root_exact w m inj k h)
  obtain ⟨G,r,i⟩ := distinct_subsequence hf small
  obtain ⟨T,t,y⟩ := compose_map r.1 k.reals
  obtain ⟨U,a,e⟩ := compose_map t p.1
  obtain ⟨V,j,n⟩ := compose_map t q.1
  refine ⟨T,G,U,V,t,?_,r,?_,a,j,e,n,?_⟩
  · intro α h
    rw [y _ h]
    exact k.member m inj wf (r.1.2 _ h).1
  · intro α h
    rw [y _ h]
    exact root_exact w m inj k (r.1.2 _ h).1
  · intro α β hα hβ u
    apply i _ _ hα hβ
    rw [e _ hα,e _ hβ,y _ hα,y _ hβ] at u
    rw [l _ (r.1.2 _ hα).1,l _ (r.1.2 _ hβ).1]
    exact u

end Height
end IU13B.ModelBT.Wadge.Rank
