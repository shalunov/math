import IU611Cumulative

/-! Transitive hulls and rank bounds. All recursion, separation and
least-counterexample arguments take place in the possibly ill-founded model. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1400000
set_option maxRecDepth 4096

open IU16410
namespace IU611.L
universe u
variable {M : Sets.{u}} {α : Type u} {E : Context M α}
variable [z : ZF M] {a b c d e f g h i j k l m n p q r s t v w x y : M.obj}

def Spread (M : Sets.{u}) (x f t : M.obj) :=
  ∀ y, M.mem y t ↔ y = x ∨ ∃ i a u, M.atPair f i a ∧ M.mem u a ∧ M.mem y u

theorem spreadExists (x : M.obj) (hf : GraphOn M f i) :
    ∃ t, Spread M x f t ∧ ∀ u, Spread M x f u → u = t := by
  obtain ⟨a,h⟩ := rangeExists hf
  suffices k : Spread M x f (adjoin M x (M.sUnion (M.sUnion a))) from
    ⟨_,k,fun _ e => z.ext _ _ (fun y => (e y).trans (k y).symm)⟩
  intro y
  rw [adjoinH,z.union_spec,or_comm]
  apply or_congr Iff.rfl
  constructor
  · rintro ⟨u,hu,hy⟩
    obtain ⟨w,hw,l⟩ := (z.union_spec ..).mp hu
    obtain ⟨_,_,e⟩ := (h _).mp hw
    exact ⟨_,_,_,e,l,hy⟩
  rintro ⟨_,_,_,e,l,hy⟩
  exact ⟨_,(z.union_spec ..).mpr ⟨_,(h _).mpr ⟨_,(val hf e).1,e⟩,l⟩,hy⟩

def spreadRule (M : Sets.{u}) [ZF M] (x : M.obj) : Rule M where
  law := fun _ f t => Spread M x f t
  describe := by intros;unfold Spread;fo
  yield := fun _ _ _ h => spreadExists x h

theorem transitiveCover (x : M.obj) : ∃ a, M.isTrans a ∧ M.mem x a := by
  obtain ⟨f,r⟩ := (spreadRule M x).existsRun (omegaOrdinal M)
  obtain ⟨a,h⟩ := rangeExists r.1
  have e (y) : M.mem y (M.sUnion a) ↔ ∃ i, M.mem i M.omega ∧ M.mem y (M.app f i) := by
    rw [z.union_spec]
    constructor
    · rintro ⟨u,hu,hy⟩
      obtain ⟨_,k,p⟩ := (h _).mp hu
      rw [(val r.1 p).2] at hy
      exact ⟨_,k,hy⟩
    exact fun ⟨i,k,l⟩ => ⟨_,(h _).mpr ⟨_,k,r.1.2 _ k⟩,l⟩
  have step (i) (hi : M.mem i M.omega) :
      ∃ g, GraphOn M g i ∧ M.sub g f ∧ Spread M x g (M.app f i) := by
    obtain ⟨_,_,u,v,p,k⟩ := r.2 i hi
    rw [(val r.1 p).2] at k
    exact ⟨_,u,v,k⟩
  obtain ⟨_,_,_,base⟩ := step _ z.infinity.1.1
  refine ⟨_,?_,(e _).mpr ⟨_,z.infinity.1.1,(base _).mpr (.inl rfl)⟩⟩
  intro y hy t ht
  obtain ⟨i,hi,k⟩ := (e _).mp hy
  have hs := z.infinity.1.2 _ hi
  obtain ⟨g,hg,sub,p⟩ := step _ hs
  have l : M.mem i (M.succ i) := succMem.mpr (.inr rfl)
  rw [←restricted r.1 hg sub l] at k
  exact (e _).mpr ⟨_,hs,(p _).mpr (.inr ⟨_,_,_,hg.2 _ l,k,ht⟩)⟩

theorem tcExists (x : M.obj) : ∃ t, TC M x t := by
  obtain ⟨_,h,k⟩ := transitiveCover x
  exact tcInside h k

theorem classInduction {P : M.obj → Prop} (d : D (Context.base M) P)
    (step : ∀ x, (∀ y, M.mem y x → P y) → P x) (x : M.obj) : P x := by
  apply Classical.byContradiction
  intro bad
  obtain ⟨b,h,k⟩ := transitiveCover x
  obtain ⟨a,ha⟩ := separate b d.not
  have w := (ha _).mpr ⟨k,bad⟩
  obtain ⟨u,hu,low⟩ := z.foundation a (fun e => z.empty_spec _ (e ▸ w))
  obtain ⟨l,n⟩ := (ha _).mp hu
  exact n (step u fun y hy => Classical.byContradiction fun q =>
    low _ hy ((ha _).mpr ⟨h _ l _ hy,q⟩))

theorem vCovers (x : M.obj) : ∃ i t, VStage M i t ∧ M.mem x t :=
  classInduction (P:=fun u => ∃ i t, VStage M i t ∧ M.mem u t)
    (by repeat' first | apply D.vStage | foStep) (fun _ => vCoversStep) x

theorem vBounds (a : M.obj) : ∃ i t, VStage M i t ∧ M.sub a t := by
  obtain ⟨_,_,h,e⟩ := vCovers a
  exact ⟨_,_,h,h.trans _ e⟩

end IU611.L
