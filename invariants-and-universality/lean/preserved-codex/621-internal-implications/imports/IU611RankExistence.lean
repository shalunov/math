import IU611Rank

/-! The union of compatible partial rank graphs is total. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

open IU16410
namespace IU611
universe u
variable {M : Sets.{u}} [z : ZF M]

local infixl:80 " ◃ " => get M
open F T
variable {B f x y : M.obj}
variable {a r d g t e i j : M.obj}

theorem maximalRank (hr : WellOrder M r a) :
    ∃ d f, Down M a r d ∧ Ranked M d r f ∧
      ∀ x t, Possible M a r x t → M.mem x d := by
  have dp := possibleDef a r
  obtain ⟨p,s,hp⟩ := dp
  obtain ⟨d,hd⟩ := z.separation (ex p) s a
  have spec (x) : M.mem x d ↔ ∃ t, Possible M a r x t := by
    rw [hd]
    simp only [exH,hp]
    refine ⟨And.right,fun k => ⟨?_,k⟩⟩
    obtain ⟨_,_,_,h,_,hx,_⟩ := k
    exact h.1 _ hx
  have tot (x) (hx : M.mem x d) : ∃ t, M.mem t M.omegaOne ∧ Possible M a r x t := by
    obtain ⟨_,e,g,h,k,he,rfl⟩ := (spec _).mp hx
    exact ⟨_,getVal k.1 he,e,g,h,k,he,rfl⟩
  have uni (x) (u v) (h : Possible M a r x u) (k : Possible M a r x v) : u = v := by
    obtain ⟨_,_,he,hg,hx,rfl⟩ := h
    obtain ⟨_,_,he',hg',hx',rfl⟩ := k
    exact rankCompatible hr he he' hg hg' hx hx'
  obtain ⟨f,hf,h⟩ := makeGraph (possibleDef a r) tot
    (fun x _ u v _ _ => uni x u v)
  have agree {b g} (hb : Down M a r b) (hg : Ranked M b r g) (x) (hx : M.mem x b) :
      M.mem x d ∧ f ◃ x = g ◃ x := by
    have k : Possible M a r x (g ◃ x) := ⟨b,g,hb,hg,hx,rfl⟩
    have hxd := (spec x).mpr ⟨_,k⟩
    exact ⟨hxd,(getMap hf hxd).trans (uni x _ _ (h x hxd) k)⟩
  have downD : Down M a r d := by
    refine ⟨fun x hx => ((hd x).mp hx).1,fun x hx y hy l => ?_⟩
    obtain ⟨b,g,hb,hg,hx',_⟩ := h x hx
    exact (agree hb hg y (hb.2 x hx' y hy l)).1
  refine ⟨d,f,downD,⟨hf,?_⟩,fun x t k => (spec x).mpr ⟨t,k⟩⟩
  intro x hx n
  obtain ⟨b,g,hb,hg,hx',_⟩ := h x hx
  rw [(agree hb hg x hx').2,hg.2 x hx']
  constructor
  · rintro ⟨j,hj,l,rfl⟩
    exact ⟨j,(agree hb hg _ hj).1,l,(agree hb hg _ hj).2⟩
  rintro ⟨j,hj,l,rfl⟩
  have hj' := hb.2 x hx' _ (downD.1 _ hj) l
  exact ⟨j,hj',l,(agree hb hg _ hj').2.symm⟩

theorem extendRank (hd : Down M a r d) (hf : Ranked M d r f) (hx : M.mem x a)
    (ne : ¬ M.mem x d) (he : Segment M a r x e) (sub : M.sub e d)
    (ht : M.mem t M.omegaOne) (image : Image M f e t) :
    Possible M a r x t := by
  let b := M.sUnion (M.pair d (M.singleton x))
  have spec (i) : M.mem i b ↔ M.mem i d ∨ i = x := by unfold b;rw [joinMem,single]
  have subB : M.sub b a := by
    intro i hi
    rcases (spec i).mp hi with hi|rfl
    · exact hd.1 _ hi
    exact hx
  have downB : Down M a r b := by
    refine ⟨subB,fun i hi j hj l => (spec j).mpr (.inl ?_)⟩
    rcases (spec i).mp hi with k|rfl
    · exact hd.2 i k _ hj l
    exact sub _ ((he j).mpr ⟨hj,l⟩)
  let P := fun i y => (M.mem i d ∧ y = f ◃ i) ∨ (i = x ∧ y = t)
  have dp : DefRel M P := by
    refine ⟨disj (conj (.mem 1 2) (T.eq 0 (.app 3 1))) (conj (.eq 1 4) (.eq 0 5)),
      push d (push f (push x (env t))),fun i y => ?_⟩
    simp [P,push,eval,env]
  have tot (i) (hi : M.mem i b) : ∃ v, M.mem v M.omegaOne ∧ P i v := by
    rcases (spec i).mp hi with k|rfl
    · exact ⟨_,getVal hf.1 k,.inl ⟨k,rfl⟩⟩
    exact ⟨_,ht,.inr ⟨rfl,rfl⟩⟩
  have un (i) (_ : M.mem i b) (v w) (_ : M.mem v M.omegaOne) (_ : M.mem w M.omegaOne)
      (h : P i v) (k : P i w) : v = w := by
    rcases h with ⟨h,rfl⟩|⟨rfl,rfl⟩ <;> rcases k with ⟨k,rfl⟩|⟨k,rfl⟩
    · rfl
    · exact (ne (k ▸ h)).elim
    · exact (ne k).elim
    rfl
  obtain ⟨g,hg,k⟩ := makeGraph dp tot un
  have subD : M.sub d b := fun j hj => (spec _).mpr (.inl hj)
  have xb := (spec x).mpr (.inr rfl)
  have gx : g ◃ x = t := by
    rw [getMap hg xb]
    exact ((k _ xb).resolve_left (fun h => ne h.1)).2
  have gd (j) (hj : M.mem j d) : g ◃ j = f ◃ j := by
    rw [getMap hg (subD _ hj)]
    exact ((k _ (subD _ hj)).resolve_right (fun h => ne (h.1 ▸ hj))).2
  refine ⟨b,g,downB,⟨hg,?_⟩,xb,gx⟩
  intro i hi n
  rcases (spec i).mp hi with hit|rfl
  · rw [gd _ hit,hf.2 _ hit]
    constructor
    · rintro ⟨j,hj,l,rfl⟩
      exact ⟨j,subD _ hj,l,gd _ hj⟩
    rintro ⟨j,hj,l,rfl⟩
    have h' := hd.2 _ hit j (subB j hj) l
    exact ⟨j,h',l,(gd _ h').symm⟩
  rw [gx,image]
  constructor
  · rintro ⟨j,hj,rfl⟩
    exact ⟨j,subD _ (sub _ hj),((he j).mp hj).2,gd _ (sub _ hj)⟩
  rintro ⟨j,hj,l,rfl⟩
  have je := (he j).mpr ⟨subB _ hj,l⟩
  exact ⟨j,je,(gd _ (sub _ je)).symm⟩

theorem rankExists (hr : WellOrder M r a)
    (count : ∀ i, M.mem i a → ∀ e, Segment M a r i e → M.AtMost e M.omega) :
    ∃ f, Ranked M a r f := by
  obtain ⟨d,f,hd,hf,max⟩ := maximalRank hr
  have sub : M.sub a d := by
    obtain ⟨b,hb⟩ := z.separation (neg (.mem 0 1)) (env d) a
    have spec (x) : M.mem x b ↔ M.mem x a ∧ ¬ M.mem x d := hb x
    intro j hj
    apply Classical.byContradiction
    intro h
    obtain ⟨i,hi,min⟩ := hr.2.2.2.2 b (fun x hx => ((spec _).mp hx).1)
      (fun e => z.empty_spec _ (e ▸ (spec j).mpr ⟨hj,h⟩))
    obtain ⟨hia,hid⟩ := (spec _).mp hi
    obtain ⟨e,he⟩ := segmentExists a r i
    have esub : M.sub e d := by
      intro x hx
      obtain ⟨ha,k⟩ := (he x).mp hx
      exact Classical.byContradiction
        (fun ne => min x ((spec _).mpr ⟨ha,ne⟩) k)
    obtain ⟨v,hv,image⟩ := rankImage hr hd hf (downSegment hr hia he) esub (count _ hia _ he)
    exact hid (max _ _ (extendRank hd hf hia hid he esub hv image))
  have e := subExt hd.1 sub
  subst d
  exact ⟨_,hf⟩

theorem countableRank (hr : WellOrder M r a) (h : M.AtMost a M.omega) :
    ∃ f η, Ranked M a r f ∧ M.mem η M.omegaOne ∧ Image M f a η := by
  obtain ⟨f,hf⟩ := rankExists hr (fun i hi _ he =>
    atMostTrans (subsetInj (downSegment hr hi he).1) h)
  obtain ⟨η,hη,k⟩ := rankImage hr (fullDown _ _) hf (fullDown _ _) (subRefl _) h
  exact ⟨f,η,hf,hη,k⟩

end IU611
