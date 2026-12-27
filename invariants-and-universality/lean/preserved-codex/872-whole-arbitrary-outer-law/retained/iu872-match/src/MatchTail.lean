import MatchOpen
import Statement872

/-!
Outside a fixed square keep every bit unchanged. Inside it allow any
assignment from a specified internal bank. Universal membership in an
open set after these changes is again open.
-/
namespace IU872.ZF.Ops
universe u
variable {V : Type u} (M : Ops V)

def Off (I K x w : V) :=
  ∀ i j, M.E i I → M.E j M.N → ¬ M.E (M.op i j) K →
    ∀ t u, M.App x i t → M.App w i u → ∀ v, M.App t j v ↔ M.App u j v

namespace Model
variable {M} (h : M.Model) {I K H O n x w z : V}
set_option maxHeartbeats 3000000

private def OffWindow (M : Ops V) (I K m x w : V) :=
  ∀ i j, M.E i I → M.E i m → M.E j m → ¬ M.E (M.op i j) K →
    ∀ t u, M.App x i t → M.App w i u → ∀ v, M.App t j v ↔ M.App u j v

/-- Each bit outside K is tested on some internal square. Agreement
on arbitrarily large squares therefore determines the limit there. -/
private theorem off_limit (si : M.Sub I M.N)
    (late : ∀ m, M.E m M.N → ∃ w, M.E w (h.space I h.tape) ∧
      OffWindow M I K m x w ∧ TakeNear M I m z w) : M.Off I K x z := by
  intro i j hi hj nk t u xt zu v
  obtain ⟨m,hm,im,jm⟩ := h.take_max (h.ind.2 _ (si i hi)) (h.ind.2 _ hj)
  obtain ⟨w,hw,off,close⟩ := late _ hm
  obtain ⟨s,_,ws,_⟩ := (h.space_iff.mp hw).2 _ hi
  have mi := im i h.ord_next
  have mj := jm j h.ord_next
  exact (off i j hi mi mj nk t s xt ws v).trans (close i j hi mi mj u s zu ws v).symm

/-- The limit inherits the entire assignment of a single approximant
at the original square. No enumeration of the bank is used. -/
private theorem bank_limit (ck : M.Cells I n K) (sh : M.Sub H (h.space K M.two))
    (hz : M.E z (h.space I h.tape)) (close : TakeNear M I n z w)
    (hit : ∃ c, M.E c H ∧ M.Matches c w) : ∃ c, M.E c H ∧ M.Matches c z := by
  obtain ⟨c,hc,cw⟩ := hit
  refine ⟨c,hc,?_⟩
  intro i j v cv
  have fc := h.space_iff.mp (sh _ hc)
  obtain ⟨i',j',hi,ni,nj,e⟩ := (ck _).mp (h.app_mem fc cv).1
  obtain ⟨rfl,rfl⟩ := h.op_inj.mp e
  obtain ⟨t,wt,tv⟩ := cw _ _ _ cv
  obtain ⟨u,_,zu,_⟩ := (h.space_iff.mp hz).2 _ hi
  exact ⟨u,zu,(close _ _ hi ni nj _ _ zu wt v).mpr tv⟩

private theorem off_uniform (si : M.Sub I M.N) (hn : M.E n M.N) (ck : M.Cells I n K)
    (sh : M.Sub H (h.space K M.two)) (opn : M.SquareOpen I (h.space I h.tape) O)
    (whole : ∀ w, M.E w (h.space I h.tape) → M.Off I K x w →
      (∃ c, M.E c H ∧ M.Matches c w) → M.E w O) :
    ∃ m, M.E m M.N ∧ ∀ w, M.E w (h.space I h.tape) → OffWindow M I K m x w →
      (∃ c, M.E c H ∧ M.Matches c w) → M.E w O := by
  apply Classical.byContradiction
  intro fail
  let Q := fun m w => ¬ M.E w O ∧ OffWindow M I K m x w ∧ ∃ c, M.E c H ∧ M.Matches c w
  have often (m) (hm : M.E m M.N) : ∃ w, M.E w (h.space I h.tape) ∧ Q m w := by
    apply Classical.byContradiction
    intro no
    refine fail ⟨m,hm,?_⟩
    intro w hw off hit
    exact Classical.byContradiction (fun bad => no ⟨w,hw,bad,off,hit⟩)
  obtain ⟨z,hz,late⟩ :=
    h.dyadic_compact si Q (by unfold Q OffWindow Matches; zf_form) often
  have off : M.Off I K x z := by
    apply h.off_limit si
    intro m hm
    obtain ⟨_,w,_,ml,hw,⟨_,equal,_⟩,close⟩ := late m hm
    exact ⟨w,hw,fun i j hi mi mj => equal i j hi (ml _ mi) (ml _ mj),close⟩
  obtain ⟨_,_,_,_,_,⟨_,_,hit⟩,close⟩ := late n hn
  have zo := whole z hz off (h.bank_limit ck sh hz close hit)
  obtain ⟨m,hm,inside⟩ := h.take_neighborhood opn zo
  obtain ⟨_,w,_,_,hw,⟨bad,_⟩,near⟩ := late m hm
  exact bad (inside w hw near)

/-- The square-open set whose points pass every allowed change on K. -/
theorem open_tail {I K H O n : V} (si : M.Sub I M.N) (hn : M.E n M.N)
    (ck : M.Cells I n K) (sh : M.Sub H (h.space K M.two))
    (opn : M.SquareOpen I (h.space I h.tape) O) :
    ∃ P, M.SquareOpen I (h.space I h.tape) P ∧ ∀ x,
      M.E x P ↔ M.E x (h.space I h.tape) ∧ ∀ w, M.E w (h.space I h.tape) →
        M.Off I K x w → (∃ c, M.E c H ∧ M.Matches c w) → M.E w O := by
  let p := fun x => ∀ w, M.E w (h.space I h.tape) → M.Off I K x w →
    (∃ c, M.E c H ∧ M.Matches c w) → M.E w O
  obtain ⟨P,r⟩ := h.sep (h.space I h.tape) p (by unfold p Off Matches; zf_form)
  refine ⟨P,⟨fun _ e => ((r _).mp e).1,?_⟩,r⟩
  intro x xp
  obtain ⟨hx,whole⟩ := (r x).mp xp
  obtain ⟨m,hm,inside⟩ := h.off_uniform si hn ck sh opn whole
  obtain ⟨A,a,ca,fa,ax,near⟩ := h.take_window si hx hm
  refine ⟨m,A,a,hm,ca,fa,ax,?_⟩
  intro y hy ay
  refine (r _).mpr ⟨hy,?_⟩
  intro w hw off hit
  refine inside w hw ?_ hit
  intro i j hi mi mj nk t u xt wu v
  obtain ⟨s,_,ys,_⟩ := (h.space_iff.mp hy).2 _ hi
  exact (near _ hy ay i j hi mi mj t s xt ys v).trans
    (off i j hi ((h.nat_props hm).1 _ mj) nk s u ys wu v)

end Model
end IU872.ZF.Ops
