import IU611OrdSquare

/-! Ordinal pairing by collapse. Agreement on overlapping squares is
proved internally, so the code is independent of the choice of bound. -/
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

def Numbering (M : Sets.{u}) (b f : M.obj) :=
  GraphOn M f b ∧ ∀ x, M.mem x b → ∀ y, M.mem y (M.app f x) ↔
    ∃ i, M.mem i b ∧ Prior M i x ∧ y = M.app f i

theorem D.numbering {b f : α → M.obj} (hb : E.V b) (hf : E.V f) :
    D E (fun t => Numbering M (b t) (f t)) := by
  let R := fun b f => GraphOn M f b ∧ ∀ x v, M.atPair f x v →
    ∀ y, M.mem y v ↔ ∃ i, M.mem i b ∧ Prior M i x ∧ M.atPair f i y
  refine D.congr (P:=fun t => R (b t) (f t)) ?_ ?_
  · unfold R; repeat' first | apply D.prior | foStep
  intro t
  constructor
  · rintro ⟨h,k⟩
    refine ⟨h,fun x hx y => ?_⟩
    rw [k _ _ (h.2 x hx)]
    apply exists_congr
    intro i
    exact and_congr_right fun hi => and_congr Iff.rfl
      ⟨fun e => (val h e).2,fun e => e.symm ▸ h.2 _ hi⟩
  rintro ⟨h,k⟩
  refine ⟨h,fun x v e y => ?_⟩
  obtain ⟨hx,rfl⟩ := val h e
  rw [k _ hx]
  apply exists_congr
  intro i
  exact and_congr_right fun hi => and_congr Iff.rfl
    ⟨fun e => e.symm ▸ h.2 _ hi,fun e => (val h e).2⟩

theorem Box.numbering (h : Box M d b) : ∃ f, Numbering M b f := by
  obtain ⟨r,_,k⟩ := binarySet b (P:=Prior M) (by apply D.binary;apply D.prior <;> fo)
  have wf : WF M b r := by
    intro s sub ne
    obtain ⟨x,hx,min⟩ := h.first sub ne
    exact ⟨_,hx,fun y hy l => min _ hy ((k _ _ (sub _ hy) (sub _ hx)).mp l)⟩
  obtain ⟨g,hg⟩ := foldExists wf
  refine ⟨g,hg.1,fun x hx y => ?_⟩
  rw [hg.step hx]
  exact exists_congr fun i => and_congr_right fun hi => and_congr (k _ _ hi hx) Iff.rfl

theorem Numbering.ord (h : Numbering M b f) (hb : Box M d b) (hx : M.mem x b) :
    M.Ordinal (M.app f x) := by
  have tr (i) (hi : M.mem i b) : M.isTrans (M.app f i) := by
    intro j hj k hk
    obtain ⟨u,hu,p,rfl⟩ := (h.2 _ hi _).mp hj
    obtain ⟨v,hv,q,rfl⟩ := (h.2 _ hu _).mp hk
    exact (h.2 _ hi _).mpr ⟨_,hv,priorTrans q p,rfl⟩
  refine ⟨tr x hx,?_,?_⟩
  · intro i hi
    obtain ⟨j,hj,_,rfl⟩ := (h.2 _ hx _).mp hi
    exact tr _ hj
  intro i j hi hj
  obtain ⟨k,hk,_,rfl⟩ := (h.2 _ hx _).mp hi
  obtain ⟨l,hl,_,rfl⟩ := (h.2 _ hx _).mp hj
  obtain ⟨_,_,_,p,_⟩ := (hb _).mp hk
  obtain ⟨_,_,_,q,_⟩ := (hb _).mp hl
  exact (p.compare q).imp (congrArg (M.app f)) (Or.imp
    (fun g => (h.2 _ hl _).mpr ⟨_,hk,g,rfl⟩)
    (fun g => (h.2 _ hk _).mpr ⟨_,hl,g,rfl⟩))

theorem Numbering.overlap (h : Numbering M b f) (k : Numbering M c g)
    (hd : M.Ordinal d) (he : M.Ordinal e) (hb : Box M d b) (hc : Box M e c)
    (hx : M.mem x b) (hy : M.mem x c) : M.app f x = M.app g x := by
  apply Classical.byContradiction
  intro ne
  let P := fun t => M.mem t c ∧ ∃ u v, M.atPair f t u ∧ M.atPair g t v ∧ u ≠ v
  obtain ⟨a,ha⟩ := separate b (P:=P) (by unfold P;fo)
  have w : M.mem x a := (ha _).mpr ⟨hx,hy,_,_,h.1.2 _ hx,k.1.2 _ hy,ne⟩
  obtain ⟨i,hi,low⟩ := hb.first (s:=a) (fun _ t => ((ha _).mp t).1)
    (fun eq => z.empty_spec _ (eq ▸ w))
  obtain ⟨l,m,u,v,hu,hv,n⟩ := (ha _).mp hi
  rw [(val h.1 hu).2,(val k.1 hv).2] at n
  have eq (j) (hj : Prior M j i) : M.app f j = M.app g j := by
    have a₁ := hb.down hd l hj
    have a₂ := hc.down he m hj
    exact Classical.byContradiction fun bad =>
      low _ ((ha _).mpr ⟨a₁,a₂,_,_,h.1.2 _ a₁,k.1.2 _ a₂,bad⟩) hj
  apply n
  apply z.ext
  intro y
  rw [h.2 _ l,k.2 _ m]
  constructor
  · rintro ⟨j,_,hj,rfl⟩
    exact ⟨_,hc.down he m hj,hj,eq _ hj⟩
  rintro ⟨j,_,hj,rfl⟩
  exact ⟨_,hb.down hd l hj,hj,(eq _ hj).symm⟩

def Address (M : Sets.{u}) (x t : M.obj) :=
  ∃ d b f, M.Ordinal d ∧ Box M d b ∧ Numbering M b f ∧ M.mem x b ∧ M.atPair f x t

def Encode (M : Sets.{u}) (i j t : M.obj) :=
  ∃ x, x = M.ordered i j ∧ Address M x t

theorem D.encode {i j t : α → M.obj} (hi : E.V i) (hj : E.V j) (ht : E.V t) :
    D E (fun u => Encode M (i u) (j u) (t u)) := by
  unfold Encode Address
  repeat' first | apply D.box | apply D.numbering | foStep

theorem encodeExists (hi : M.Ordinal i) (hj : M.Ordinal j) :
    ∃ t, M.Ordinal t ∧ Encode M i j t := by
  obtain ⟨m,hm⟩ := peakExists hi hj
  have hd := succOrdinal hm.ord
  obtain ⟨b,hb⟩ := boxExists hd
  obtain ⟨f,hf⟩ := hb.numbering
  have hx := (hb _).mpr ⟨_,_,_,hm,succMem.mpr (.inr rfl)⟩
  exact ⟨_,hf.ord hb hx,_,rfl,_,_,_,hd,hb,hf,hx,hf.1.2 _ hx⟩

theorem Address.unique (h : Address M x t) (k : Address M x v) : t = v := by
  obtain ⟨_,_,_,hd,hb,hf,hx,e⟩ := h
  obtain ⟨_,_,_,he,hc,hg,hy,l⟩ := k
  exact (val hf.1 e).2.trans ((hf.overlap hg hd he hb hc hx hy).trans (val hg.1 l).2.symm)

theorem Address.distinct (h : Address M x t) (k : Address M y t) (l : Prior M x y) : False := by
  obtain ⟨_,_,_,hd,hb,hf,hy,e⟩ := k
  have hx := hb.down hd hy l
  have eq := h.unique ⟨_,_,_,hd,hb,hf,hx,hf.1.2 _ hx⟩
  exact irreflexive _ ((hf.2 _ hy _).mpr ⟨_,hx,l,(val hf.1 e).2.symm.trans eq⟩)

theorem Encode.inj (h : Encode M i j t) (w : Encode M k l t) : i = k ∧ j = l := by
  obtain ⟨x,rfl,h⟩ := h
  obtain ⟨y,rfl,w⟩ := w
  have u {x} (p : Address M x t) : ∃ m i j, Peak M x m i j := by
    obtain ⟨_,_,_,_,hb,_,hx,_⟩ := p
    obtain ⟨_,_,_,k,_⟩ := (hb _).mp hx
    exact ⟨_,_,_,k⟩
  obtain ⟨_,_,_,p⟩ := u h
  obtain ⟨_,_,_,q⟩ := u w
  exact orderedEq.mp ((p.compare q).resolve_right fun e =>
    e.elim (h.distinct w) (w.distinct h))

end IU611.L
