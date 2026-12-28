import ProbeCapture1634

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000
noncomputable section
namespace IU1634.Internal
open IUActualGroundForcing ZFSet MixedBV.Ground MixedBV.Ground.Relative
universe u
variable {M l : ZFSet.{u}}

variable (B : Ground M l) {a b c t K Y : ZFSet.{u}} {P : Plain M a b c}

def Occupied (M w i : ZFSet.{u}) := ∃ A ∈ M, ∃ R ∈ M, ∃ D ∈ M, ∃ S ∈ M,
  Pieces M w A R D S ∧ i ∈ D

theorem occupied_raw {p A R D S i} (h : Occupied M (Raw p A R D S) i) : i ∈ D := by
  obtain ⟨_,_,_,_,_,_,_,_,t,l⟩ := h
  obtain ⟨rfl,rfl,rfl,rfl⟩ := pieces_of_raw t
  exact l

def Supports (M Y Z : ZFSet.{u}) :=
  ∀ w ∈ Y, ∀ i, Occupied M w i → i ∈ Z

include B in
theorem thin_support (v : Levels M l a b c t) (k : Square M K) (m : AtMost M K Y)
    (sub : Y ⊆ P.full.carrier) :
    ∃ Z, AtMost M K Z ∧ Supports M Y Z := by
  have ym := m.1
  let L := relation Y c (Occupied M)
  have lm : L ∈ M := B.rel ym v.third.1 (by unfold Occupied Pieces; internal_def)
  let Z := ZFSet.sep (fun x => ∃ y ∈ M, pair y x ∈ L) c
  have zm : Z ∈ M := B.sep v.third.1 (by internal_def)
  have rank := Ranked.mul B (v.bc B).2 (k.rank k.mem (B.idBound k.mem))
  refine ⟨_,⟨zm,k.union B v.third.1 ym lm rank m.2 ?_ zm (fun _ u => (mem_sep.mp u).1) ?_⟩,?_⟩
  · intro y i
    obtain ⟨_,_,_,D,_,rfl,h⟩ := to_form P (sub i)
    have b := (v.steps B).1.reduce B h.inner h.second.2.1
    exact ⟨D,h.inner,h.second.1,B.compose h.inner k.mem b (k.omega_le B),
      fun _ _ g => occupied_raw (rel_mem.mp g).2.2⟩
  · intro x t
    obtain ⟨_,y,_,g⟩ := mem_sep.mp t
    exact ⟨y,(rel_mem.mp g).1,g⟩
  intro y i x h
  obtain ⟨_,_,_,_,_,rfl,t⟩ := to_form P (sub i)
  have u := t.second.1 (occupied_raw h)
  exact mem_sep.mpr ⟨u,_,B.transitive ym i,rel_mem.mpr ⟨i,u,h⟩⟩

def PoolAvoid (M c Y U i x : ZFSet.{u}) := x ∉ Y ∧ RowPool M c U i x

include B in
theorem disjoint_family (v : StepBound M b c) (m : AtMost M b Y) :
    ∃ F ∈ M, Injects b c F ∧ ∀ i x, pair i x ∈ F → x ∉ Y := by
  have k := v.square B
  obtain ⟨U,um,u⟩ := k.bound
  have ym := m.1
  have cm := v.mem
  let L := relation b c (fun i x => PoolAvoid M c Y U i x)
  have lm : L ∈ M := B.rel v.base.mem cm (by unfold PoolAvoid RowPool; internal_def)
  obtain ⟨F,fm,f,s⟩ := Ranked.pick B (k.rank cm (B.idBound cm)) v.base.mem lm (by
    intro i g
    have a := v.next.2.1.1.1 _ v.next.1 _ g
    obtain ⟨j,jc,x,xc,e,n⟩ := fresh_in_pool B v m um u a
    exact ⟨x,xc,rel_mem.mpr ⟨g,xc,n,_,B.transitive cm jc,jc,_,
      B.space.pairing (B.transitive cm a) (B.transitive cm jc),rfl,e⟩⟩)
  refine ⟨_,fm,⟨f,?_⟩,fun _ _ g => (rel_mem.mp (s g)).2.2.1⟩
  intro i j x a b
  obtain ⟨_,_,_,_,_,_,_,_,rfl,e⟩ := rel_mem.mp (s a)
  obtain ⟨_,_,_,_,_,_,_,_,rfl,t⟩ := rel_mem.mp (s b)
  exact (pair_inj.mp (u.2 _ _ _ e t)).1

end IU1634.Internal
