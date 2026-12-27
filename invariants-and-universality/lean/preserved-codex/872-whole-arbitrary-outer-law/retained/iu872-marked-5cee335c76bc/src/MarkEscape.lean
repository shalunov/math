import MarkAlternate
namespace IU872.ZF.Ops.Model
universe u
variable {V : Type u} {M : Ops V} (h : M.Model)
set_option maxHeartbeats 4800000
noncomputable section
open ArrayData
variable {D q L b f g W F R P A B C X Y H G J U S T : V}
variable {i j k n m l a x y z t r u v w s p e : V}

variable {Z K : V}

/-- Address a single row by an actual recursive program, using the
internal pairing table and a possibly nonstandard constant. -/
theorem mark_row_le (ht : M.E t h.tape) (hi : M.E i M.N) (hx : M.E x h.tape)
    (row : RowBits h t i x) : h.TuringLe x t := by
  let a : BN M := ⟨i,hi⟩
  let p := (h.brK t a).pair (BR.I h t)
  obtain ⟨g,hg,comp⟩ := h.rec_comp ⟨h.space_iff.mp (h.tape_sub _ ht),h.turing_refl _⟩ p.rt
  have eq : x = g := by
    apply h.fun_ext (h.space_iff.mp (h.tape_sub _ hx)) hg.1
    intro j hj b jb
    let c : BN M := ⟨j,hj⟩
    have w : M.App p.g j (h.bp a c).val := by
      have e := p.app c
      simp only [p,BR.pair_app,h.brK_app,BR.ii] at e
      exact e
    exact comp w ((row _ _ (h.benc a c) _).mp jb)
  exact eq.symm ▸ hg.2

theorem mark_count_iff_bound (sub : M.Sub A h.tape) :
    M.Countable A ↔ ∃ t, M.E t h.tape ∧ ∀ x, M.E x A → h.TuringLe x t := by
  constructor
  · intro c
    obtain ⟨t,ht,ls⟩ := h.mark_countable_tape sub c
    refine ⟨t,ht,?_⟩
    intro x hx
    obtain ⟨i,hi,row⟩ := ls _ hx
    exact h.mark_row_le ht hi (sub _ hx) row
  · rintro ⟨t,ht,w⟩
    obtain ⟨g,ty,det,all⟩ := h.match_programs ht
    obtain ⟨f,ff,e⟩ := h.least_map A (fun x i => M.App g i x) (by zf_form) (by
      intro x hx
      obtain ⟨i,c⟩ := all _ (h.partial_tape (sub _ hx)) (w _ hx)
      exact ⟨i,(ty _ _ c).1,c⟩)
    exact ⟨_,ff,fun _ _ _ a b => det _ _ _ (e _ _ a).1 (e _ _ b).1⟩

/-- Fix the parent output before choosing a route. The collision
center, the child record, and the instruction are then fixed before
the history length and before any proposed oracle bound. -/
def MarkEscape (W R H J Z K : V) :=
  ∀ C, M.Sub C W → h.TapeFull (fun x => M.E x C) →
    ∃ y r, h.MarkRecord M.zero y r ∧
      ∀ T, MarkRoute M T C Z → ∃ x i s, M.E x C ∧ M.App R x y ∧ M.App J (M.op r s) i ∧
        (M.App H (M.op x M.zero) r ∧ ∃ u, M.App T x (M.op (M.op x M.zero) u) ∧
          M.App H u s ∧ M.App K (M.op (M.op x M.zero) u) i) ∧
        ∀ n, M.E n M.N → ∀ v, M.E v h.tape →
          ∃ w u, M.E w C ∧ M.Same n x w ∧ ¬ h.TuringLe w v ∧ M.App R w y ∧
            M.App H (M.op w M.zero) r ∧ M.App T w (M.op (M.op w M.zero) u) ∧
            M.App H u s ∧ M.App K (M.op (M.op w M.zero) u) i

theorem mark_escape (sub : M.Sub W h.tape) (c : h.MarkCrowded W R P H J Z K) :
    h.MarkEscape W R H J Z K := by
  intro C cw full
  obtain ⟨y,A,r,_,_,ae,_,tag,run⟩ := c _ cw full
  refine ⟨y,r,tag,?_⟩
  intro T route
  obtain ⟨x,i,s,xa,_,ri,dense⟩ := run T route
  refine ⟨x,i,s,((ae _).mp xa).1,((ae _).mp xa).2,ri,?_,?_⟩
  · obtain ⟨_,xb,_,_,all⟩ := dense _ h.ind.1
    exact (all _ xb).2
  intro n hn v hv
  obtain ⟨B,_,ba,big,w⟩ := dense n hn
  apply Classical.byContradiction
  intro bad
  apply big
  have bt : M.Sub B h.tape := fun _ e => sub _ (cw _ ((ae _).mp (ba _ e)).1)
  refine (h.mark_count_iff_bound bt).mpr ⟨v,hv,?_⟩
  intro z zb
  obtain ⟨same,zr,u,zu,us,ki⟩ := w _ zb
  obtain ⟨zc,zy⟩ := (ae _).mp (ba _ zb)
  exact Classical.byContradiction fun no => bad ⟨z,u,zc,same,no,zy,zr,zu,us,ki⟩

theorem mark_escape_not_thin (s : h.SingleReading D q L b f g W F)
    (pairs : h.MarkPairs W f H J Z K) (bad : h.MarkEscape W R H J Z K) :
    ¬ h.CommonThin W R := by
  rintro ⟨C,cw,full,thin⟩
  obtain ⟨y,r,tag,run⟩ := bad _ cw full
  obtain ⟨T,t⟩ := h.mark_identity_route s pairs cw
  obtain ⟨_,_,_,_,_,_,_,escape⟩ := run _ t
  obtain ⟨A,c,ae⟩ := thin _ tag.1
  have sub : M.Sub A h.tape := fun _ a => s.regular.sub _ (cw _ ((ae _).mp a).1)
  obtain ⟨v,hv,w⟩ := (h.mark_count_iff_bound sub).mp c
  obtain ⟨x,_,xc,_,no,xy,_⟩ := escape _ h.ind.1 _ hv
  exact no (w _ ((ae _).mpr ⟨xc,xy⟩))

end
end IU872.ZF.Ops.Model
