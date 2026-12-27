import IU13BRankExtend

/-! One rank-preserving refinement. A pair consisting of a cover member
and the new digit works at unboundedly many ordinal heights. The next
set of indices is internal, still rich, and every one of its trees
contains the longer prefix. -/
namespace IU13B.ModelBT.Wadge.Rank
open IU16410 IU16410.ZFCModel IU13B.ModelBT.Line.Lz
universe u
variable {M : ZFCModel.{u}}
variable {F d W P t b a e s n i j k x y f g h u v α β γ : M.obj}
variable {A B C D E H I J K L R S T U V X Y Z : M.obj}

def choiceAt (M : ZFCModel.{u}) (E D s z γ : M.obj) :=
  ∃ U j α e, z = M.ordered U j ∧ M.mem α D ∧ M.mem α U ∧ room M E α s γ ∧
    M.atPair E α e ∧ M.atPair e γ j

theorem choose_cell (c : family M d E H) (a : M.sub D M.omegaOne)
    (r : rich M M.omegaOne E D s) (cov : Cover M M.omega M.omegaOne C) :
    ∃ U j, M.mem U C ∧ M.mem j M.omega ∧ ∀ β, M.mem β M.omegaOne →
      ∃ α γ, M.mem α D ∧ M.mem α U ∧ room M E α s γ ∧
        M.atPair (M.app E α) γ j ∧ M.mem β γ := by
  obtain ⟨P,p⟩ := M.cartesian C M.omega
  obtain ⟨R,w⟩ := M.relate P M.omegaOne (push E (push D (M.env s)))
    (fun a => choiceAt M (a 2) (a 3) (a 4) (a 0) (a 1))
    (by unfold choiceAt
        repeat first | apply dRoom | apply IU16410.ZFCModel.D.atom | apply IU16410.ZFCModel.D.some |
          apply IU16410.ZFCModel.D.orderedEq | apply IU16410.ZFCModel.D.both |
          apply IU16410.ZFCModel.D.atPair)
  change M.Rel P M.omegaOne R (choiceAt M E D s) at w
  obtain ⟨_,u⟩ := c.maps
  obtain ⟨z,hz,l⟩ := cofinal_cell w (count_product p cov.1 (M.refl_bound _)) (fun γ hγ => by
    obtain ⟨α,hα,v⟩ := r γ hγ
    have k := a _ hα
    have t : M.mem γ α := by obtain ⟨_,_,_,g,_⟩ := v; exact g
    obtain ⟨U,hU,m⟩ := cov.2.2 _ k
    obtain ⟨hj,b⟩ := (c.digits _ k).2 _ t
    exact ⟨_,(p _).mpr ⟨_,_,hU,hj,rfl⟩,_,_,_,_,rfl,hα,m,v,(u.2 _ k).2,b⟩)
  obtain ⟨U,j,hU,hj,rfl⟩ := (p _).mp hz
  refine ⟨U,j,hU,hj,?_⟩
  intro β hβ
  obtain ⟨γ,_,q,_,_,α,e,t,k,m,b,g,v⟩ := l β hβ
  obtain ⟨rfl,rfl⟩ := ordered_inj (M := M) t
  rw [← map_at u g] at v
  exact ⟨α,γ,k,m,b,v,q⟩

def realizes (M : ZFCModel.{u}) (E s α : M.obj) :=
  ∃ e, M.atPair E α e ∧ descending M e s

theorem dRealizes (M : ZFCModel.{u}) (E s α : Nat) :
    M.D (fun v => realizes M (v E) (v s) (v α)) := by
  unfold realizes descending
  int16410

theorem refinement (c : family M d E H) (a : M.sub D M.omegaOne)
    (r : rich M M.omegaOne E D s) (cov : Cover M M.omega M.omegaOne C)
    (p : M.Map s n M.omega) (hn : M.mem n M.omega) :
    ∃ B u, M.sub B D ∧ M.Map u (M.succ n) M.omega ∧ M.sub s u ∧
      (∃ U, M.mem U C ∧ M.sub B U) ∧ rich M M.omegaOne E B u ∧
      ∀ α, M.mem α B → realizes M E u α := by
  obtain ⟨U,j,hU,hj,w⟩ := choose_cell c a r cov
  obtain ⟨u,m,b⟩ := longer_word p hj
  obtain ⟨B,l⟩ := M.cut D (push U (push E (M.env u)))
    (fun v => M.mem (v 0) (v 1) ∧ realizes M (v 2) (v 3) (v 0))
    (by apply IU16410.ZFCModel.D.both; · apply IU16410.ZFCModel.D.atom
        apply dRealizes)
  change ∀ α, M.mem α B ↔ M.mem α D ∧ M.mem α U ∧ realizes M E u α at l
  refine ⟨B,u,fun _ h => ((l _).mp h).1,m,?_,⟨U,hU,fun _ h => ((l _).mp h).2.1⟩,?_,
    fun _ h => ((l _).mp h).2.2⟩
  · intro z hz
    obtain ⟨i,hi,rfl⟩ := p.1 z hz
    exact (b _ _).mpr (.inl (p.2 _ hi).2)
  · intro β hβ
    obtain ⟨α,γ,hα,k,g,v,q⟩ := w _ hβ
    have g' := g.extend c (a _ hα) p hn b v q
    refine ⟨α,(l _).mpr ⟨hα,k,?_⟩,g'⟩
    obtain ⟨e,h,d,_⟩ := g'
    exact ⟨e,h,d⟩

end IU13B.ModelBT.Wadge.Rank
