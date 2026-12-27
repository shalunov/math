import IU611StackIndex

/-! Closure of the internal truth sets under logical operations. A truth
set carries its actual formula and a derivation in the fixed structure. -/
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

def Truth (M : Sets.{u}) (a b v : M.obj) := ∃ p, Derives M a b p v

theorem D.truth {a b v : α → M.obj} (ha : E.V a) (hb : E.V b) (hv : E.V v) :
    D E (fun x => Truth M (a x) (b x) (v x)) := by
  unfold Truth
  repeat' first | apply D.derives | foStep

theorem truthFalse (a b : M.obj) : Truth M a b M.empty :=
  ⟨_,derivesAtom (.inl ⟨rfl,rfl⟩)⟩

theorem Truth.imp (h : Truth M a b v) (k : Truth M a b w) :
    ∃ t, Truth M a b t ∧ ∀ s, M.mem s b → (M.mem s t ↔ (M.mem s v → M.mem s w)) := by
  obtain ⟨_,u⟩ := h
  obtain ⟨_,l⟩ := k
  obtain ⟨t,ht⟩ := separate b (P:=fun s => M.mem s v → M.mem s w) (by fo)
  exact ⟨_,⟨_,derivesImpl u l ⟨isNode ..,ht⟩⟩,fun s hs => (ht s).trans (and_iff_right hs)⟩

theorem Truth.neg (h : Truth M a b v) :
    ∃ t, Truth M a b t ∧ ∀ s, M.mem s b → (M.mem s t ↔ ¬ M.mem s v) := by
  obtain ⟨_,k,l⟩ := h.imp (truthFalse ..)
  exact ⟨_,k,fun s hs => (l s hs).trans
    ⟨fun g p => z.empty_spec _ (g p),fun g p => (g p).elim⟩⟩

theorem Truth.conj (h : Truth M a b v) (k : Truth M a b w) :
    ∃ t, Truth M a b t ∧ ∀ s, M.mem s b → (M.mem s t ↔ M.mem s v ∧ M.mem s w) := by
  obtain ⟨_,kw,ew⟩ := k.neg
  obtain ⟨_,p,q⟩ := h.imp kw
  obtain ⟨_,u,l⟩ := p.neg
  refine ⟨_,u,fun s hs => ?_⟩
  rw [l _ hs,q _ hs,ew _ hs]
  simp

theorem Truth.all (h : Truth M a b v) :
    ∃ w, Truth M a b w ∧ ∀ s, M.mem s b → (M.mem s w ↔
      ∀ x, M.mem x a → ∀ t, M.mem t b → Pushes M x s t → M.mem t v) := by
  obtain ⟨_,u⟩ := h
  obtain ⟨w,k⟩ := separate b (P:=fun s =>
    ∀ x, M.mem x a → ∀ t, M.mem t b → Pushes M x s t → M.mem t v)
    (by repeat' stackStep)
  exact ⟨_,⟨_,derivesAll u ⟨isNode ..,k⟩⟩,fun s hs => (k s).trans (and_iff_right hs)⟩

theorem Truth.ex (h : Truth M a b v) :
    ∃ w, Truth M a b w ∧ ∀ s, M.mem s b → (M.mem s w ↔
      ∃ x t, M.mem x a ∧ M.mem t b ∧ Pushes M x s t ∧ M.mem t v) := by
  obtain ⟨_,k,l⟩ := h.neg
  obtain ⟨_,u,p⟩ := k.all
  obtain ⟨_,q,m⟩ := u.neg
  refine ⟨_,q,fun s hs => ?_⟩
  rw [m _ hs,p _ hs]
  constructor
  · intro no
    exact Classical.byContradiction fun bad => no fun x hx t ht e =>
      (l _ ht).mpr fun g => bad ⟨_,_,hx,ht,e,g⟩
  rintro ⟨_,_,hx,ht,e,g⟩ r
  exact (l _ ht).mp (r _ hx _ ht e) g

theorem atomicEq (hb : Stacks M a b) (hi : M.mem i M.omega) (hj : M.mem j M.omega) :
    ∃ v, Truth M a b v ∧ ∀ s, M.mem s b → (M.mem s v ↔ M.app s i = M.app s j) := by
  obtain ⟨v,hv⟩ := separate b (P:=fun s => ∃ x, M.atPair s i x ∧ M.atPair s j x) (by fo)
  refine ⟨_,⟨_,derivesAtom (.inr ⟨_,_,hi,hj,.inl ⟨isNode ..,hv⟩⟩)⟩,fun s hs => ?_⟩
  have m := (hb s).mp hs
  rw [hv,and_iff_right hs]
  constructor
  · rintro ⟨_,e,g⟩
    exact (val (graph m) e).2.symm.trans (val (graph m) g).2
  intro h
  exact ⟨_,(m.2 _ hi).2,h.symm ▸ (m.2 _ hj).2⟩

theorem atomicMem (hb : Stacks M a b) (hi : M.mem i M.omega) (hj : M.mem j M.omega) :
    ∃ v, Truth M a b v ∧ ∀ s, M.mem s b → (M.mem s v ↔ M.mem (M.app s i) (M.app s j)) := by
  obtain ⟨v,hv⟩ := separate b
    (P:=fun s => ∃ x y, M.atPair s i x ∧ M.atPair s j y ∧ M.mem x y) (by fo)
  refine ⟨_,⟨_,derivesAtom (.inr ⟨_,_,hi,hj,.inr ⟨isNode ..,hv⟩⟩)⟩,fun s hs => ?_⟩
  have m := (hb s).mp hs
  rw [hv,and_iff_right hs]
  constructor
  · rintro ⟨_,_,e,g,k⟩
    rw [(val (graph m) e).2,(val (graph m) g).2] at k
    exact k
  exact fun e => ⟨_,_,(m.2 _ hi).2,(m.2 _ hj).2,e⟩

end IU611.L
