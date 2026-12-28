import WordSupport1634

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000
noncomputable section
namespace IU1634.Internal
open IUActualGroundForcing ZFSet MixedBV.Ground MixedBV.Ground.Relative
universe u
variable {M l : ZFSet.{u}}

variable (B : Ground M l) {a b c t p q A R D S C U E T i j x : ZFSet.{u}} {P : Plain M a b c}

def ErasePoint (S i x : ZFSet.{u}) := ZFSet.sep (fun z => ¬ z = pair i x) S

theorem erase_sub : ErasePoint S i x ⊆ S := fun _ t => (mem_sep.mp t).1

theorem erase_locks (l : Locks b D S E T) (n : pair i x ∉ T) :
    Locks b D (ErasePoint S i x) E T := by
  have a : T ⊆ ErasePoint S i x := fun _ t => mem_sep.mpr ⟨l.2.1 t,fun e => n (e ▸ t)⟩
  exact ⟨l.1,a,fun u h v k ne y e =>
    ⟨fun t => (l.2.2 u h v k ne y e).mp ⟨erase_sub t.1,erase_sub t.2⟩,fun t => ⟨a t.1,a t.2⟩⟩⟩

include B in
theorem Form.erase (v : Levels M l a b c t) (h : Form P p A R D S)
    (im : i ∈ M) (xm : x ∈ M) : Form P p A R D (ErasePoint S i x) := by
  have sm : ErasePoint S i x ∈ M := B.sep h.thin (by internal_def)
  refine ⟨h.add,h.outer,h.top,h.inner,sm,h.first,⟨h.second.1,h.second.2.1,
    fun _ t => h.second.2.2.1 (erase_sub t),?_⟩,fun _ t => h.agrees (erase_sub t)⟩
  intro r d
  obtain ⟨W,m,u,s,f⟩ := h.second.2.2.2 r d
  have rm := B.transitive h.inner d
  let Z := ZFSet.sep (fun y => pair r y ∈ ErasePoint S i x) b
  have zm : Z ∈ M := B.sep v.second.1 (by internal_def)
  have w : Z ⊆ W := fun _ t => (f _ (mem_sep.mp t).1).mpr (erase_sub (mem_sep.mp t).2)
  have k := (v.steps B).1
  exact ⟨Z,zm,fun _ t => (mem_sep.mp t).1,
    ⟨_,k.next.1,B.compose zm B.nat (B.below_sub zm m w) (k.reduce B m s)⟩,
    fun _ t => mem_sep.trans (and_iff_right t)⟩

include B in
theorem Form.erase_le (v : Levels M l a b c t) (h : Form P p A R D S)
    (im : i ∈ M) (xm : x ∈ M) (z : P.full.Conditions) (u : P.full.le ⟨_,h.mem⟩ z)
    (n : ¬ ThinHas M z.val i x) : P.full.le ⟨_,(h.erase B v im xm).mem⟩ z := by
  obtain ⟨_,_,_,_,_,e,k⟩ := to_form P z.property
  obtain rfl : z = ⟨_,k.mem⟩ := Subtype.ext e
  obtain ⟨f,o,l⟩ := h.extract k u
  exact (h.erase B v im xm).le B k f o (erase_locks l (fun m =>
    n ⟨_,k.outer,_,k.top,_,k.inner,_,k.thin,k.pieces B,m⟩))

include B in
theorem thin_occupied (r : P.full.Conditions) (h : ThinHas M r.val i x) : Occupied M r.val i := by
  obtain ⟨_,_,_,_,_,e,k⟩ := to_form P r.property
  rw [e] at h ⊢
  exact ⟨_,k.outer,_,k.top,_,k.inner,_,k.thin,k.pieces B,
    (pair_mem_prod.mp (k.second.2.2.1 (thin_raw h))).1⟩

def Blocked (M w i x : ZFSet.{u}) :=
  ∃ j ∈ M, Activates M w j i x

include B in
theorem erase_block (v : Levels M l a b c t) (h : Form P p A R D S)
    (im : i ∈ M) (xm : x ∈ M) (u : pair i x ∈ S) (n : i ≠ j) (g : pair j x ∈ S) :
    Blocked M (Raw p A R D (ErasePoint S i x)) i x := by
  have k := h.erase B v im xm
  have a := (pair_mem_prod.mp (h.second.2.2.1 g)).1
  have b := (pair_mem_prod.mp (h.second.2.2.1 u)).1
  have m : pair j x ∈ ErasePoint S i x := mem_sep.mpr ⟨g,fun e => n (pair_inj.mp e).1.symm⟩
  have jm := B.transitive h.inner a
  exact ⟨j,jm,_,k.outer,_,k.top,_,k.inner,_,k.thin,k.pieces B,m,b,
    fun e => (mem_sep.mp e).2 rfl,j,jm,a,n,m⟩

end IU1634.Internal
