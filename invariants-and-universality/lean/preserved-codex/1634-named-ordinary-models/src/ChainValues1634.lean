import InternalChain1634

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000
noncomputable section
namespace IU1634.Internal
open IUActualGroundForcing ZFSet MixedBV.Ground MixedBV.Ground.Relative
universe u
variable {M l : ZFSet.{u}}

variable (B : Ground M l) {R : InternalForcing M} {X Y H σ a : ZFSet.{u}}

structure Chain (R : InternalForcing M) (a : ZFSet.{u}) : Prop where
  ranked : Ranked M R.carrier
  limit : ∀ D ∈ M, AntichainIn R D → Below M D a

def ChoicesAt (M C O H p y x : ZFSet.{u}) :=
  ∃ q ∈ M, q ∈ C ∧ pair q p ∈ O ∧ Reports M H q x y

def Possible (R : InternalForcing M) (X H p y : ZFSet.{u}) :=
  ZFSet.sep (ChoicesAt M R.carrier R.orderCode H p y) X

include B in
theorem possible_mem (R : InternalForcing M) (hx : X ∈ M) (hh : H ∈ M)
    (p : R.Conditions) {y} (hy : y ∈ M) : Possible R X H p.val y ∈ M := by
  have u := R.carrier_mem
  have v := R.order_mem
  have z := R.down u p.property
  apply B.sep hx
  unfold ChoicesAt Reports
  internal_def

include B in
theorem Chain.values (r : Chain R a) (ha : a ∈ M) (h : Reading R X Y σ H)
    (p : R.Conditions) (sep : Separates R H p) {y} (hy : y ∈ M) :
    Below M (Possible R X H p.val y) a := by
  let W := Possible R X H p.val y
  have hh := h.mem
  have wm := possible_mem B R h.left hh p hy
  have pm := R.down R.carrier_mem p.property
  have o := R.order_mem
  let L := relation W R.carrier (fun x q => pair q p.val ∈ R.orderCode ∧ Reports M H q x y)
  have lm : L ∈ M := B.rel wm R.carrier_mem (by unfold Reports; internal_def)
  obtain ⟨F,fm,f,s⟩ := Ranked.pick B r.ranked wm lm (by
    intro x u
    obtain ⟨_,q,_,qc,t⟩ := mem_sep.mp u
    exact ⟨q,qc,rel_mem.mpr ⟨u,qc,t⟩⟩)
  let D := ZFSet.sep (fun q => ∃ x ∈ M, pair x q ∈ F) R.carrier
  have dm : D ∈ M := B.sep R.carrier_mem (by internal_def)
  have hit {x q} (t : pair x q ∈ F) :
      ∃ e : q ∈ R.carrier, R.le ⟨q,e⟩ p ∧ Positive R H ⟨q,e⟩ x y := by
    obtain ⟨_,c,l,_,_,rfl,m⟩ := rel_mem.mp (s t)
    exact ⟨c,l,m⟩
  have anti : AntichainIn R D := by
    refine ⟨fun _ u => (mem_sep.mp u).1,?_⟩
    intro u v i j z b c
    obtain ⟨_,x,_,i⟩ := mem_sep.mp i
    obtain ⟨_,t,_,j⟩ := mem_sep.mp j
    obtain ⟨_,a,m⟩ := hit i
    obtain ⟨_,_,n⟩ := hit j
    have eq := sep z (R.trans (p := z) (q := u) (r := p) b a) x t y
      (h.down B (p := u) (q := z) b m) (h.down B (p := v) (q := z) c n)
    subst t
    exact Subtype.ext (func_single f i j)
  have wd : Below M W D := by
    refine ⟨F,fm,⟨?_,f.2⟩,?_⟩
    · intro z u
      obtain ⟨x,e,q,t,rfl⟩ := mem_prod.mp (f.1 u)
      exact pair_mem_prod.mpr ⟨e,mem_sep.mpr ⟨t,x,B.transitive wm e,u⟩⟩
    intro x t q i j
    obtain ⟨e,l,m⟩ := hit i
    obtain ⟨_,_,n⟩ := hit j
    exact sep ⟨q,e⟩ l x t y m n
  exact B.compose wm ha wd (r.limit D dm anti)

end IU1634.Internal
