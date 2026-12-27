import IU1772Update
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 2600000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native
open IUActualGroundForcing ZFSet
variable {M D U A R L V T E J H K i x y z p q r : ZFSet.{u}}

/-! Rows consist of a support set and a binary incidence graph. All bounds
are measured by injections *in M* into smaller ordinals. -/
variable {n t e a f b g a' f' b' g' : ZFSet.{u}}

def SmallIn (M c X : ZFSet.{u}) :=
  ∃ s ∈ c, OrdinalSet s ∧ Relative.Below M X s

def payload (t f a : ZFSet.{u}) := ZFSet.sep (fun y => pair a y ∈ f) t

theorem payload_iff : y ∈ payload t f a ↔ y ∈ t ∧ pair a y ∈ f := mem_sep

def Tier (M e t c a f : ZFSet.{u}) :=
  a ⊆ e ∧ f ⊆ prod a t ∧ SmallIn M c a ∧
    ∀ i ∈ e, payload t f i ∈ M ∧ SmallIn M c (payload t f i)

theorem Tier.off {c : ZFSet.{u}} (h : Tier M e t c a f) (hi : i ∉ a) :
    payload t f i = ∅ :=
  (eq_empty _).mpr fun _ k => hi (pair_mem_prod.mp (h.2.1 (payload_iff.mp k).2)).1

/-- First argument is stronger. Distinct occupied rows in the weaker
condition have exactly their old intersection, even for empty rows. -/
def Lock (a f b g : ZFSet.{u}) := b ⊆ a ∧ g ⊆ f ∧
  ∀ i ∈ b, ∀ j ∈ b, i ≠ j → ∀ y : ZFSet.{u},
    (pair i y ∈ f ∧ pair j y ∈ f) ↔ (pair i y ∈ g ∧ pair j y ∈ g)

theorem Lock.refl : Lock a f a f :=
  ⟨fun _ h => h,fun _ h => h,fun _ _ _ _ _ _ => Iff.rfl⟩

theorem Lock.trans (h : Lock a f b g) (k : Lock b g a' f') : Lock a f a' f' :=
  ⟨fun _ z => h.1 (k.1 z),fun _ z => h.2.1 (k.2.1 z),fun i hi j hj ne y =>
    (h.2.2 i (k.1 hi) j (k.1 hj) ne y).trans (k.2.2 i hi j hj ne y)⟩

theorem inclusion_iff (hg : g ⊆ prod b t) (hb : b ⊆ e) :
    g ⊆ f ↔ ∀ i ∈ e, payload t g i ⊆ payload t f i := by
  constructor
  · intro h _ _ _ k
    exact payload_iff.mpr ((payload_iff.mp k).imp_right (fun m => h m))
  · intro h z hz
    obtain ⟨i,hi,y,hy,rfl⟩ := mem_prod.mp (hg hz)
    exact (payload_iff.mp (h i (hb hi) (payload_iff.mpr ⟨hy,hz⟩))).2

/-- Literal decoded three clauses of the preparation row order. -/
def Grows (e t a f b g : ZFSet.{u}) := b ⊆ a ∧
  (∀ i ∈ e, payload t g i ⊆ payload t f i) ∧
  ∀ i ∈ b, ∀ j ∈ b, i ≠ j →
    payload t f i ∩ payload t f j = payload t g i ∩ payload t g j

theorem lock_iff {c : ZFSet.{u}} (hf : Tier M e t c a f) (hg : Tier M e t c b g) :
    Lock a f b g ↔ Grows e t a f b g := by
  unfold Lock Grows
  rw [inclusion_iff hg.2.1 hg.1 (f := f)]
  apply and_congr_right
  intro _
  apply and_congr_right
  intro _
  constructor
  · intro h i hi j hj ne
    apply ZFSet.ext
    intro y
    rw [mem_inter,mem_inter,payload_iff,payload_iff,payload_iff,payload_iff]
    have k := h i hi j hj ne y
    exact ⟨fun ⟨⟨a,m⟩,b,l⟩ => ⟨⟨a,(k.mp ⟨m,l⟩).1⟩,b,(k.mp ⟨m,l⟩).2⟩,
      fun ⟨⟨a,m⟩,b,l⟩ => ⟨⟨a,(k.mpr ⟨m,l⟩).1⟩,b,(k.mpr ⟨m,l⟩).2⟩⟩
  · intro h i hi j hj ne y
    constructor
    · rintro ⟨m,l⟩
      have hy := (pair_mem_prod.mp (hf.2.1 m)).2
      have k : y ∈ payload t f i ∩ payload t f j :=
        mem_inter.mpr ⟨payload_iff.mpr ⟨hy,m⟩,payload_iff.mpr ⟨hy,l⟩⟩
      rw [h i hi j hj ne] at k
      exact ⟨(payload_iff.mp (mem_inter.mp k).1).2,(payload_iff.mp (mem_inter.mp k).2).2⟩
    · rintro ⟨m,l⟩
      have hy := (pair_mem_prod.mp (hg.2.1 m)).2
      have k : y ∈ payload t g i ∩ payload t g j :=
        mem_inter.mpr ⟨payload_iff.mpr ⟨hy,m⟩,payload_iff.mpr ⟨hy,l⟩⟩
      rw [← h i hi j hj ne] at k
      exact ⟨(payload_iff.mp (mem_inter.mp k).1).2,(payload_iff.mp (mem_inter.mp k).2).2⟩

variable (W : Space M)

include W in
theorem edge_right (hf : f ∈ M) (hy : pair i y ∈ f) : y ∈ M :=
  W.down (W.down (W.down hf hy) (show ({i,y} : ZFSet.{u}) ∈ pair i y from
    mem_pair.mpr (.inr rfl))) (mem_pair.mpr (.inr rfl))

section
variable {B : Type (u+1)} {c : Env M B} {d k l m s : B → ZFSet.{u}}
include W

def belowTest (hc : Slot c d) (ha : Slot c k) :
    Test c (fun v => SmallIn M (d v) (k v)) :=
  Test.someIn W hc ((Test.ordinal W Slot.new).and
    (Test.Below W ha.up Slot.new))

def payloadTest (ht : Slot c d) (hf : Slot c k) (hi : Slot c l) (hy : Slot c m) :
    Test c (fun v => m v = payload (d v) (k v) (l v)) := by
  apply ((subTest W hy ht).and (Test.every W ht ((Test.mem Slot.new hy.up).iff
    (Test.edge W hi.up Slot.new hf.up)))).iff_of
  intro v _
  constructor
  · rintro ⟨sub,h⟩
    apply ZFSet.ext
    intro y
    rw [payload_iff]
    exact ⟨fun e => ⟨sub e,(h y (sub e)).mp e⟩,fun e => (h y e.1).mpr e.2⟩
  · intro h
    dsimp only
    rw [h]
    exact ⟨fun _ e => (payload_iff.mp e).1,fun _ hy => payload_iff.trans (and_iff_right hy)⟩

def tierTest (he : Slot c d) (ht : Slot c k) (hc : Slot c l) (ha : Slot c m) (hf : Slot c s) :
    Test c (fun v => Tier M (d v) (k v) (l v) (m v) (s v)) := by
  have pay := Test.every W he ((payloadTest W ht.up.up hf.up.up Slot.new.up Slot.new).and
    (belowTest W hc.up.up Slot.new)).ex
  apply ((subTest W ha he).and ((Test.every W hf (Test.prod W ha.up ht.up Slot.new)).and
    ((belowTest W hc ha).and pay))).iff_of
  intro v _
  unfold Tier
  refine and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl ?_))
  constructor
  · intro h j hj
    obtain ⟨y,hy,eq,bound⟩ := h j hj
    dsimp only at eq bound
    subst y
    exact ⟨hy,bound⟩
  · intro h j hj
    exact ⟨_,(h j hj).1,rfl,(h j hj).2⟩

def lockTest (ha : Slot c d) (hf : Slot c k) (hb : Slot c l) (hg : Slot c m) :
    Test c (fun v => Lock (d v) (k v) (l v) (m v)) := by
  have common {w : B → ZFSet.{u}} (hl : Slot c w) :=
    (Test.edge W Slot.new.up.up Slot.new hl.up.up.up).and
    (Test.edge W Slot.new.up Slot.new hl.up.up.up)
  apply ((subTest W hb ha).and ((subTest W hg hf).and (Test.every W hb (Test.every W hb.up
    ((Test.eq Slot.new.up Slot.new).not.imp ((common hf).iff (common hg)).all))))).iff_of
  intro v hv
  unfold Lock
  refine and_congr Iff.rfl (and_congr Iff.rfl ?_)
  constructor
  · intro h i hi j hj ne y
    exact ⟨fun e => (h i hi j hj ne y (edge_right W (hf.inside hv) e.1)).mp e,
      fun e => (h i hi j hj ne y (edge_right W (hg.inside hv) e.1)).mpr e⟩
  · exact fun h i hi j hj ne y _ => h i hi j hj ne y

end

end MixedBV.Ground.Relative.Native
end
