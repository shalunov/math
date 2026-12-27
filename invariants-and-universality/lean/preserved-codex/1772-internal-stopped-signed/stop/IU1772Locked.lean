import IU1772Tier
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

/-! Internal two-tier preparation, encoded by ((A,I),(B,J)). The domains
are independent. Only the incidence sets impose cross-tier coherence. -/

def pack (a f b g : ZFSet.{u}) := pair (pair a f) (pair b g)

abbrev Four := ZFSet.{u} → ZFSet.{u} → ZFSet.{u} → ZFSet.{u} → Prop

def ReadRows (M p : ZFSet.{u}) (F : Four.{u}) :=
  ∃ a ∈ M, ∃ f ∈ M, ∃ b ∈ M, ∃ g ∈ M, p = pack a f b g ∧ F a f b g

def Prep (M n t e p : ZFSet.{u}) :=
  ReadRows M p fun a f b g => Tier M e t t a f ∧ Tier M e t n b g ∧ g ⊆ f

def Stronger (M p q : ZFSet.{u}) :=
  ReadRows M p fun a f b g =>
    ReadRows M q fun c h d k => Lock a f c h ∧ Lock b g d k

variable {a f b g a' f' b' g' n t e : ZFSet.{u}}

theorem rows_iff {F : Four.{u}} :
    ReadRows M (pack a f b g) F ↔ a ∈ M ∧ f ∈ M ∧ b ∈ M ∧ g ∈ M ∧ F a f b g := by
  constructor
  · rintro ⟨c,hc,h,hh,d,hd,k,hk,eq,w⟩
    obtain ⟨u,l⟩ := pair_inj.mp eq
    obtain ⟨rfl,rfl⟩ := pair_inj.mp u
    obtain ⟨rfl,rfl⟩ := pair_inj.mp l
    exact ⟨hc,hh,hd,hk,w⟩
  · rintro ⟨ha,hf,hb,hg,w⟩
    exact ⟨_,ha,_,hf,_,hb,_,hg,rfl,w⟩

theorem prep_iff : Prep M n t e (pack a f b g) ↔
    a ∈ M ∧ f ∈ M ∧ b ∈ M ∧ g ∈ M ∧ Tier M e t t a f ∧ Tier M e t n b g ∧
    ∀ i ∈ e, payload t g i ⊆ payload t f i := by
  unfold Prep
  rw [rows_iff]
  exact and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ =>
    and_congr_right fun _ => and_congr_right fun _ =>
    and_congr_right fun h => inclusion_iff h.2.1 h.1

theorem Prep.refl (hp : Prep M n t e p) : Stronger M p p := by
  obtain ⟨a,ha,f,hf,b,hb,g,hg,rfl,_⟩ := hp
  exact rows_iff.mpr ⟨ha,hf,hb,hg,rows_iff.mpr ⟨ha,hf,hb,hg,Lock.refl,Lock.refl⟩⟩

theorem Stronger.trans (h : Stronger M p q) (k : Stronger M q r) : Stronger M p r := by
  obtain ⟨a,ha,f,hf,b,hb,g,hg,rfl,c,_,m,_,d,_,l,_,rfl,up,lo⟩ := h
  obtain ⟨_,_,_,_,s,hs,i,hi,y,hy,j,hj,rfl,u,v⟩ := rows_iff.mp k
  exact rows_iff.mpr ⟨ha,hf,hb,hg,rows_iff.mpr ⟨hs,hi,hy,hj,up.trans u,lo.trans v⟩⟩

theorem stronger_iff (hp : Prep M n t e (pack a f b g)) (hq : Prep M n t e (pack a' f' b' g')) :
    Stronger M (pack a f b g) (pack a' f' b' g') ↔
    Grows e t a f a' f' ∧ Grows e t b g b' g' := by
  obtain ⟨ha,hf,hb,hg,u,v,_⟩ := prep_iff.mp hp
  obtain ⟨hc,hh,hd,hk,u',v',_⟩ := prep_iff.mp hq
  rw [← lock_iff u u',← lock_iff v v']
  constructor
  · intro h
    exact (rows_iff.mp (rows_iff.mp h).2.2.2.2).2.2.2.2
  · exact fun h => rows_iff.mpr ⟨ha,hf,hb,hg,rows_iff.mpr ⟨hc,hh,hd,hk,h⟩⟩

variable (W : Space M)
section
variable {B : Type (u+1)} {c : Env M B} {d k l m s : B → ZFSet.{u}}
include W

def packTest (hp : Slot c d) (ha : Slot c k) (hf : Slot c l) (hb : Slot c m) (hg : Slot c s) :
    Test c (fun v => d v = pack (k v) (l v) (m v) (s v)) := by
  apply ((Test.pairIs W ha.up.up hf.up.up Slot.new.up).and
    ((Test.pairIs W hb.up.up hg.up.up Slot.new).and
    (Test.pairIs W Slot.new.up Slot.new hp.up.up))).ex.ex.iff_of
  intro v hv
  constructor
  · rintro ⟨x,_,y,_,hx,hy,h⟩
    dsimp only at hx hy h
    subst x y
    exact h
  · intro h
    exact ⟨_,W.pairing (ha.inside hv) (hf.inside hv),_,
      W.pairing (hb.inside hv) (hg.inside hv),rfl,rfl,h⟩

def rowsTest (hp : Slot c d) (F : B → Four.{u}) (test : Test c.more.more.more.more
    (fun z => F z.2.2.2.2 z.2.2.2.1 z.2.2.1 z.2.1 z.1)) :
    Test c (fun v => ReadRows M (d v) (F v)) :=
  ((packTest W hp.up.up.up.up Slot.new.up.up.up Slot.new.up.up Slot.new.up Slot.new).and
    test).ex.ex.ex.ex

def prepTest (hn : Slot c d) (ht : Slot c k) (he : Slot c l) (hp : Slot c m) :
    Test c (fun v => Prep M (d v) (k v) (l v) (m v)) :=
  rowsTest W hp (fun v a f b g =>
    Tier M (l v) (k v) (k v) a f ∧ Tier M (l v) (k v) (d v) b g ∧ g ⊆ f)
    ((tierTest W he.up.up.up.up ht.up.up.up.up ht.up.up.up.up Slot.new.up.up.up Slot.new.up.up).and
    ((tierTest W he.up.up.up.up ht.up.up.up.up hn.up.up.up.up Slot.new.up Slot.new).and
      (subTest W Slot.new Slot.new.up.up)))

def strongerTest (hp : Slot c d) (hq : Slot c k) :
    Test c (fun v => Stronger M (d v) (k v)) :=
  rowsTest W hp (fun v a f b g => ReadRows M (k v) fun i h j r => Lock a f i h ∧ Lock b g j r)
    (rowsTest W hq.up.up.up.up (fun v i h j r =>
      Lock v.2.2.2.1 v.2.2.1 i h ∧ Lock v.2.1 v.1 j r)
      ((lockTest W Slot.new.up.up.up.up.up.up.up Slot.new.up.up.up.up.up.up
        Slot.new.up.up.up Slot.new.up.up).and
      (lockTest W Slot.new.up.up.up.up.up Slot.new.up.up.up.up Slot.new.up Slot.new)))

end

def vacant := pack (∅ : ZFSet.{u}) ∅ ∅ ∅
def occupied (i : ZFSet.{u}) := pack ∅ ∅ {i} ∅

theorem SmallIn.empty (hm : (∅ : ZFSet.{u}) ∈ M) (h : OrdinalSet D) (hd : D ∈ n) :
    SmallIn M n ∅ :=
  ⟨D,hd,h,∅,hm,⟨fun _ k => (notMem_empty _ k).elim,fun _ k => (notMem_empty _ k).elim⟩,
    fun _ _ _ k => (notMem_empty _ k).elim⟩

include W in
theorem SmallIn.single (hm : D ∈ M) (h : OrdinalSet D) (hd : D ∈ n) (hi : i ∈ D) :
    SmallIn M n {i} := by
  have m := W.down hm hi
  refine ⟨D,hd,h,_,singleton_mem W (W.pairing m m),⟨?_,?_⟩,?_⟩
  · intro z hz
    rw [mem_singleton.mp hz]
    exact pair_mem_prod.mpr ⟨mem_singleton.mpr rfl,hi⟩
  · intro x hx
    rw [mem_singleton.mp hx]
    exact ⟨i,mem_singleton.mpr rfl,fun _ k => (pair_inj.mp (mem_singleton.mp k)).2⟩
  · intro x y z hx hy
    exact (pair_inj.mp ((mem_singleton.mp hx).trans (mem_singleton.mp hy).symm)).1

theorem blank (hm : (∅ : ZFSet.{u}) ∈ M) (h : OrdinalSet D) (hd : D ∈ n)
    (ha : a ⊆ e) (small : SmallIn M n a) : Tier M e t n a ∅ := by
  refine ⟨ha,fun _ k => (notMem_empty _ k).elim,small,fun i _ => ?_⟩
  have eq : payload t ∅ i = ∅ := (eq_empty _).mpr fun _ k =>
    notMem_empty _ (payload_iff.mp k).2
  rw [eq]
  exact ⟨hm,SmallIn.empty hm h hd⟩

theorem vacant_top (hp : Prep M n t e p) (h : (∅ : ZFSet.{u}) ∈ M) :
    Stronger M p vacant := by
  obtain ⟨a,ha,f,hf,b,hb,g,hg,rfl,_⟩ := hp
  have l (x y : ZFSet.{u}) : Lock x y ∅ ∅ :=
    ⟨fun _ k => (notMem_empty _ k).elim,fun _ k => (notMem_empty _ k).elim,
      fun _ k => (notMem_empty _ k).elim⟩
  exact rows_iff.mpr ⟨ha,hf,hb,hg,rows_iff.mpr ⟨h,h,h,h,l _ _,l _ _⟩⟩

theorem occupied_strict : ¬ Stronger M vacant (occupied i) := by
  intro h
  have k := (rows_iff.mp (rows_iff.mp h).2.2.2.2).2.2.2.2.2.1
  exact notMem_empty _ (k (mem_singleton.mpr rfl))

end MixedBV.Ground.Relative.Native
end
