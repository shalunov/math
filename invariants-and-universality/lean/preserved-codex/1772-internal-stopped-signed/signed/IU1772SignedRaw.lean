import IU1772AllStopped
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 4600000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed
open IUActualGroundForcing ZFSet
variable {M D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}

/-! Codes for the raw alphabet and support, including all prefix cuts.
The source tag t for the second sign is outside t by foundation. -/

def image (x z : ZFSet.{u}) := pair x z
def outside (t z : ZFSet.{u}) := pair t z
def letters (t : ZFSet.{u}) := prod (insert t t) t
def entries (e t : ZFSet.{u}) := prod e (letters t)

theorem disjoint (hx : x ∈ t) : image x z ≠ outside t w := by
  intro h
  have eq := (pair_inj.mp h).1
  subst x
  exact mem_asymm hx hx

theorem shapes : a ∈ letters t ↔
    (∃ x ∈ t, ∃ z ∈ t, a = image x z) ∨ ∃ z ∈ t, a = outside t z := by
  constructor
  · intro h
    obtain ⟨x,hx,z,hz,rfl⟩ := mem_prod.mp h
    rcases mem_insert_iff.mp hx with rfl|e
    · exact .inr ⟨z,hz,rfl⟩
    · exact .inl ⟨_,e,z,hz,rfl⟩
  · rintro (⟨x,hx,z,hz,rfl⟩|⟨z,hz,rfl⟩)
    · exact pair_mem_prod.mpr ⟨mem_insert_of_mem _ hx,hz⟩
    · exact pair_mem_prod.mpr ⟨mem_insert _ _,hz⟩

def Short (M n U : ZFSet.{u}) := ZFSet.sep (fun f => f ∈ M ∧ SmallIn M n f) (powerset U)

theorem short_iff : f ∈ Short M n U ↔ f ⊆ U ∧ f ∈ M ∧ SmallIn M n f :=
  mem_sep.trans (and_congr mem_powerset Iff.rfl)

def trim (j t f : ZFSet.{u}) := part j (letters t) f

theorem trim_read : pair i a ∈ trim j t f ↔ pair i a ∈ f ∧ i ∈ j ∧ a ∈ letters t :=
  part_pair

theorem trim_mono (h : f ⊆ g) : trim j t f ⊆ trim j t g :=
  fun _ e => mem_inter.mpr ⟨h (mem_inter.mp e).1,(mem_inter.mp e).2⟩

theorem trim_twice (h : i ⊆ j) : trim i t (trim j t f) = trim i t f := by
  apply ZFSet.ext
  intro z
  constructor
  · intro hz
    have k := mem_inter.mp hz
    exact mem_inter.mpr ⟨(mem_inter.mp k.1).1,k.2⟩
  · intro hz
    obtain ⟨k,hz⟩ := mem_inter.mp hz
    obtain ⟨x,hx,y,hy,rfl⟩ := mem_prod.mp hz
    exact trim_read.mpr ⟨trim_read.mpr ⟨k,h hx,hy⟩,hx,hy⟩

theorem trim_at_zero : trim ∅ t f = ∅ := by
  apply (eq_empty _).mpr
  intro z h
  obtain ⟨x,hx,_⟩ := mem_prod.mp (mem_inter.mp h).2
  exact notMem_empty _ hx

variable (W : Space M)
include W

theorem sep_mem (hu : U ∈ M) {v} (hv : Params M v) (d : ZFSet.{u} → Prop)
    (test : Test (root M v) d) : ZFSet.sep d U ∈ M := by
  obtain ⟨Y,hy,e⟩ := select W hu hv test
  have eq : Y = ZFSet.sep d U := ZFSet.ext fun z => (e z).trans mem_sep.symm
  exact eq ▸ hy

theorem letters_mem (ht : t ∈ M) : letters t ∈ M := by
  have e : ({t} : ZFSet.{u}) ∪ t = insert t t := by
    apply ZFSet.ext
    intro z
    rw [mem_union,mem_singleton,mem_insert_iff]
  exact W.prod (e ▸ W.union (singleton_mem W ht) ht) ht

theorem short_mem (hn : n ∈ M) (hu : U ∈ M) : Short M n U ∈ M := by
  obtain ⟨X,hx,k⟩ := W.power hu
  have v := two hn hu
  obtain ⟨Y,hy,h⟩ := select W hx v (belowTest W (parameter v 0) input)
  suffices Y = Short M n U by exact this ▸ hy
  apply ZFSet.ext
  intro z
  rw [h,k,short_iff]
  exact ⟨fun ⟨⟨a,b⟩,c⟩ => ⟨b,a,c⟩,fun ⟨b,a,c⟩ => ⟨⟨a,b⟩,c⟩⟩

theorem small_sub (hn : n ∈ M) (h : SmallIn M n f) (hg : g ∈ M) (sub : g ⊆ f) : SmallIn M n g := by
  obtain ⟨s,hs,o,F,hF,l,k⟩ := h
  have m := W.down hn hs
  refine ⟨s,hs,o,_,inter_mem W hF (W.prod hg m),⟨fun _ e => (mem_inter.mp e).2,?_⟩,
    fun _ _ _ a b => k _ _ _ (mem_inter.mp a).1 (mem_inter.mp b).1⟩
  intro x hx
  obtain ⟨y,e,r⟩ := l.2 x (sub hx)
  exact ⟨y,mem_inter.mpr ⟨e,pair_mem_prod.mpr ⟨hx,(pair_mem_prod.mp (l.1 e)).2⟩⟩,
    fun _ u => r _ (mem_inter.mp u).1⟩

theorem trim_small (hn : n ∈ M) (hj : j ∈ M) (ht : t ∈ M)
    (h : f ∈ Short M n (entries e t)) : trim j t f ∈ Short M n (entries j t) := by
  obtain ⟨_,hf,k⟩ := short_iff.mp h
  have m := inter_mem W hf (W.prod hj (letters_mem W ht))
  exact short_iff.mpr ⟨fun _ h => (mem_inter.mp h).2,m,small_sub W hn k m (fun _ h => (mem_inter.mp h).1)⟩

theorem cut_code (hn : n ∈ M) (he : e ∈ M) (hj : j ∈ M) (ht : t ∈ M) :
    let C := Short M n (entries e t)
    let D := Short M n (entries j t)
    let F := pairSep (fun p q => q = trim j t p) C D
    F ∈ M ∧ IsFunc C D F ∧ ∀ p ∈ C, ∀ q, pair p q ∈ F ↔ q = trim j t p := by
  intro C D F
  have l := letters_mem W ht
  have v := two hj l
  have k (p) (hp : p ∈ C) (q) : pair p q ∈ F ↔ q = trim j t p := by
    refine rel_pair.trans ⟨fun z => z.2.2,?_⟩
    rintro rfl
    exact ⟨hp,trim_small W hn hj ht hp,rfl⟩
  refine ⟨relation W (short_mem W hn (W.prod he l)) (short_mem W hn (W.prod hj l)) v _
    (partTest W (parameter v 0).up.up (parameter v 1).up.up Slot.new.up Slot.new),
    ⟨rel_sub,?_⟩,k⟩
  exact fun p hp => ⟨_,(k p hp _).mpr rfl,fun _ z => (k p hp _).mp z⟩

end MixedBV.Ground.Relative.Native.Signed
end
