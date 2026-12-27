import IU611InnerZF

/-! Recursion on arbitrary internally well-founded relations. Each
partial solution is defined on a predecessor-closed subset. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 800000

open IU16410
namespace IU611.L
universe u
variable {M : Sets.{u}} {α : Type u}
variable [z : ZF M] {a b c d e f g i j x y t : M.obj}
variable {E : Context M α} {p q v w h k s : M.obj}
variable {r u : M.obj}

def WF (M : Sets.{u}) (b r : M.obj) :=
  ∀ c, M.sub c b → c ≠ M.empty → ∃ x, M.mem x c ∧ ∀ y, M.mem y c → ¬ M.atPair r y x

def Fold (M : Sets.{u}) (b r f : M.obj) :=
  GraphOn M f b ∧ ∀ x, M.mem x b → ∀ y, M.mem y (M.app f x) ↔
    ∃ i, M.mem i b ∧ M.atPair r i x ∧ M.atPair f i y

def Partial (M : Sets.{u}) (b r x y : M.obj) :=
  ∃ d f, Down M b r d ∧ Fold M d r f ∧ M.mem x d ∧ M.atPair f x y

theorem D.wf {b r : α → M.obj} (hb : E.V b) (hr : E.V r) :
    D E (fun x => WF M (b x) (r x)) := by unfold WF;fo

theorem D.fold {b r f : α → M.obj} (hb : E.V b) (hr : E.V r) (hf : E.V f) :
    D E (fun x => Fold M (b x) (r x) (f x)) := by
  let P := fun b r f => GraphOn M f b ∧ ∀ x t, M.atPair f x t → ∀ y,
    M.mem y t ↔ ∃ i, M.mem i b ∧ M.atPair r i x ∧ M.atPair f i y
  refine D.congr (P:=fun x => P (b x) (r x) (f x)) ?_ ?_
  · unfold P;fo
  intro x
  constructor
  · exact fun h => ⟨h.1,fun i hi => h.2 i _ (h.1.2 _ hi)⟩
  rintro ⟨hg,h⟩
  refine ⟨hg,fun i t l => ?_⟩
  obtain ⟨hi,rfl⟩ := val hg l
  exact h i hi

theorem D.partialD {b r i y : α → M.obj} (hb : E.V b) (hr : E.V r) (hi : E.V i) (hy : E.V y) :
    D E (fun x => Partial M (b x) (r x) (i x) (y x)) := by
  unfold Partial Down
  repeat' first | apply D.fold | foStep

theorem Fold.step (hf : Fold M b r f) (hx : M.mem x b) (y : M.obj) :
    M.mem y (M.app f x) ↔ ∃ i, M.mem i b ∧ M.atPair r i x ∧ y = M.app f i := by
  rw [hf.2 x hx]
  apply exists_congr
  intro i
  refine and_congr_right fun hi => and_congr Iff.rfl ?_
  exact ⟨fun e => (val hf.1 e).2, fun e => e.symm ▸ hf.1.2 i hi⟩

theorem foldCompatible (hw : WF M b r) (hd : Down M b r d) (he : Down M b r e)
    (hf : Fold M d r f) (hg : Fold M e r g) (hx : M.mem x d) (hy : M.mem x e) :
    M.app f x = M.app g x := by
  apply Classical.byContradiction
  intro ne
  let P := fun i => M.mem i e ∧ ∃ u v, M.atPair f i u ∧ M.atPair g i v ∧ u ≠ v
  obtain ⟨c,hc⟩ := separate d (P:=P) (by unfold P;fo)
  have lt : M.mem x c := (hc x).mpr ⟨hx,hy,_,_,hf.1.2 _ hx,hg.1.2 _ hy,ne⟩
  obtain ⟨i,hi,mn⟩ := hw c (fun _ h => hd.1 _ ((hc _).mp h).1)
    (fun k => z.empty_spec _ (k ▸ lt))
  obtain ⟨di,ei,u,v,hu,hv,hne⟩ := (hc _).mp hi
  rw [(val hf.1 hu).2,(val hg.1 hv).2] at hne
  have eq (j) (dj : M.mem j d) (ej : M.mem j e) (rj : M.atPair r j i) :
      M.app f j = M.app g j := Classical.byContradiction fun bad =>
    mn _ ((hc _).mpr ⟨dj,ej,_,_,hf.1.2 _ dj,hg.1.2 _ ej,bad⟩) rj
  apply hne
  apply z.ext
  intro y
  rw [hf.step di,hg.step ei]
  constructor
  · rintro ⟨j,dj,rj,rfl⟩
    have ej := he.2 _ ei _ (hd.1 _ dj) rj
    exact ⟨_,ej,rj,eq _ dj ej rj⟩
  rintro ⟨j,ej,rj,rfl⟩
  have dj := hd.2 _ di _ (he.1 _ ej) rj
  exact ⟨_,dj,rj,(eq _ dj ej rj).symm⟩

theorem foldUnique (hw : WF M b r) (hf : Fold M b r f) (hg : Fold M b r g) : f = g :=
  graphExt hf.1 hg.1 fun _ h => foldCompatible hw (fullDown ..) (fullDown ..) hf hg h h

theorem foldMax (hw : WF M b r) :
    ∃ d f, Down M b r d ∧ Fold M d r f ∧ ∀ x y, Partial M b r x y → M.mem x d := by
  obtain ⟨d,hd⟩ := separate b (P:=fun x => ∃ y, Partial M b r x y)
    (by repeat' first | apply D.partialD | foStep)
  have mx (x y) (h : Partial M b r x y) : M.mem x d := by
    refine (hd _).mpr ⟨?_,_,h⟩
    obtain ⟨_,_,k,_,hx,_⟩ := h
    exact k.1 _ hx
  have dom (e f) (he : Down M b r e) (hf : Fold M e r f) : M.sub e d :=
    fun _ h => mx _ _ ⟨_,_,he,hf,h,hf.1.2 _ h⟩
  have down : Down M b r d := by
    refine ⟨fun _ h => ((hd _).mp h).1,fun i hi j hj rj => ?_⟩
    obtain ⟨_,_,_,_,he,hg,h,_⟩ := (hd _).mp hi
    exact dom _ _ he hg _ (he.2 _ h _ hj rj)
  have tot (x) (hx : M.mem x d) : ∃ y, Partial M b r x y ∧ ∀ u, Partial M b r x u → u = y := by
    obtain ⟨_,y,k⟩ := (hd _).mp hx
    refine ⟨y,k,?_⟩
    obtain ⟨e,g,he,hg,hx,l⟩ := k
    rintro u ⟨w,f,hv,hf,hy,n⟩
    exact (val hf.1 n).2.trans ((foldCompatible hw hv he hf hg hy hx).trans (val hg.1 l).2.symm)
  obtain ⟨f,hf,k⟩ := buildGraph d (R:=Partial M b r)
    (by repeat' first | apply D.partialD | foStep) tot
  refine ⟨d,f,down,⟨hf,fun i hi y => ?_⟩,mx⟩
  obtain ⟨e,g,he,hg,hx,n⟩ := k i hi
  have eq (j) (hj : M.mem j e) : M.app f j = M.app g j := by
    obtain ⟨w,h,hw',hh,hj',l⟩ := k j (dom e g he hg _ hj)
    exact (val hh.1 l).2.trans (foldCompatible hw hw' he hh hg hj' hj)
  rw [(val hg.1 n).2,hg.step hx]
  constructor
  · rintro ⟨j,hj,l,rfl⟩
    rw [←eq j hj]
    exact ⟨j,dom e g he hg _ hj,l,hf.2 _ (dom e g he hg _ hj)⟩
  rintro ⟨j,hj,l,m⟩
  have hj' := he.2 _ hx _ (down.1 _ hj) l
  exact ⟨_,hj',l,(val hf m).2.trans (eq j hj')⟩

end IU611.L
