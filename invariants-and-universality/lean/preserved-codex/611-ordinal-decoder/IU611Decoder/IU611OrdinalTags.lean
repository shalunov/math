import IU611ShortTests

/-! Uniform ordinal tags for two sets of ordinals. Each parameter can
be recovered without access to the original pair or an upper bound. -/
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

variable {u : M.obj}

theorem Encode.unique (h : Encode M i j t) (k : Encode M i j v) : t = v := by
  obtain ⟨_,rfl,h⟩ := h
  obtain ⟨_,rfl,k⟩ := k
  exact h.unique k

theorem Encode.ordinal (h : Encode M i j t) : M.Ordinal t := by
  obtain ⟨_,_,_,_,_,_,hb,hf,hx,k⟩ := h
  rw [(val hf.1 k).2]
  exact hf.ord hb hx

def Tag (M : Sets.{u}) (u v w : M.obj) :=
  ∀ t, M.mem t w ↔ (∃ i, M.mem i u ∧ Encode M M.empty i t) ∨
    ∃ j, M.mem j v ∧ Encode M M.one j t

theorem D.tag {u v w : α → M.obj} (hu : E.V u) (hv : E.V v) (hw : E.V w) :
    D E (fun x => Tag M (u x) (v x) (w x)) := by
  unfold Tag;repeat' first | apply D.encode | foStep

theorem tagExists (hu : Ordinals M u) (hv : Ordinals M v) :
    ∃ w, Tag M u v w := by
  have h {x k} (hx : Ordinals M x) (hk : M.Ordinal k) :
      ∃ y, ∀ t, M.mem t y ↔ ∃ i, M.mem i x ∧ Encode M k i t := by
    apply replace x (R:=Encode M k) (by apply D.encode <;> fo)
    intro i hi
    obtain ⟨_,_,e⟩ := encodeExists hk (hx _ hi)
    exact ⟨_,e,fun _ l => l.unique e⟩
  obtain ⟨x,e⟩ := h hu (emptyOrdinal M)
  obtain ⟨y,f⟩ := h hv (succOrdinal (emptyOrdinal M))
  exact ⟨join M x y,fun t => joinH.trans (or_congr (e _) (f _))⟩

theorem Tag.ord (h : Tag M u v w) : Ordinals M w := by
  intro i hi
  rcases (h _).mp hi with ⟨_,_,e⟩|⟨_,_,e⟩ <;> exact e.ordinal

theorem Tag.unique (h : Tag M u v w) (g : Tag M u v t) : w = t :=
  z.ext _ _ (fun i => (h i).trans (g i).symm)

theorem Tag.first (h : Tag M u v w) (hu : Ordinals M u) (i : M.obj) :
    M.mem i u ↔ ∃ t, M.mem t w ∧ Encode M M.empty i t := by
  constructor
  · intro hi
    obtain ⟨_,_,e⟩ := encodeExists (emptyOrdinal M) (hu _ hi)
    exact ⟨_,(h _).mpr (.inl ⟨_,hi,e⟩),e⟩
  rintro ⟨_,ht,e⟩
  rcases (h _).mp ht with ⟨_,k,g⟩|⟨_,_,g⟩
  · exact (g.inj e).2 ▸ k
  exact (nonzero _ (g.inj e).1).elim

theorem Tag.second (h : Tag M u v w) (hv : Ordinals M v) (i : M.obj) :
    M.mem i v ↔ ∃ t, M.mem t w ∧ Encode M M.one i t := by
  constructor
  · intro hi
    obtain ⟨_,_,e⟩ := encodeExists (succOrdinal (emptyOrdinal M)) (hv _ hi)
    exact ⟨_,(h _).mpr (.inr ⟨_,hi,e⟩),e⟩
  rintro ⟨_,ht,e⟩
  rcases (h _).mp ht with ⟨_,_,g⟩|⟨_,k,g⟩
  · exact (nonzero _ (e.inj g).1).elim
  exact (g.inj e).2 ▸ k

theorem Tag.inj (h : Tag M u v w) (g : Tag M a b w) (hu : Ordinals M u)
    (hv : Ordinals M v) (ha : Ordinals M a) (hb : Ordinals M b) : u = a ∧ v = b :=
  ⟨z.ext _ _ (fun i => (h.first hu i).trans (g.first ha i).symm),
    z.ext _ _ (fun i => (h.second hv i).trans (g.second hb i).symm)⟩

def TaggedOD (M : Sets.{u}) [ZF M] (w x : M.obj) :=
  ∃ u v, Ordinals M u ∧ Ordinals M v ∧ Tag M u v w ∧ RelativeOD M u v x

theorem tagExact (h : Tag M u v w) (hu : Ordinals M u) (hv : Ordinals M v) :
    TaggedOD M w x ↔ RelativeOD M u v x := by
  refine ⟨?_,fun e => ⟨_,_,hu,hv,h,e⟩⟩
  rintro ⟨_,_,ha,hb,k,e⟩
  obtain ⟨rfl,rfl⟩ := h.inj k hu hv ha hb
  exact e

theorem defectTagged (hu : Ordinals M u) (h : ODDefect M s b u) :
    ∃ a t x w, M.mem a s ∧ TC M a t ∧ M.AtMost t M.omega ∧ M.mem x t ∧
      Tag M u (M.app b a) w ∧ Ordinals M w ∧ TaggedOD M w t ∧ ¬ TaggedOD M w x := by
  obtain ⟨_,_,_,ha,hv,ht,m,l,hx,g⟩ := h
  obtain ⟨_,k⟩ := tagExists hu hv
  exact ⟨_,_,_,_,ha,ht,m,hx,k,k.ord,(tagExact k hu hv).mpr l,fun e => g ((tagExact k hu hv).mp e)⟩

end IU611.L
