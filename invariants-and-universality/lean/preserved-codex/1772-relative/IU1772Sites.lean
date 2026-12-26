import IU1772Arithmetic
/-! The ordinal arguments, regular values and cofinality maps are objects of the transitive set. Successor and double-successor tables are formed by Separation on the internal product. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 1800000
noncomputable section
universe u
namespace MixedBV.Ground.Relative
open IUActualGroundForcing ZFSet
variable {M : ZFSet.{u}} (P : InternalForcing M)


variable {N D L V W S : ZFSet.{u}} (U : Space N)

def RegularRow (N D L V : ZFSet.{u}) :=
  IsFunc D L V ∧
  (∀ i ∈ D, ∀ r ∈ L, pair i r ∈ V → D ∈ r ∧ Regular N r) ∧
  ∀ t ∈ L, ∃ i ∈ D, ∃ r ∈ L, pair i r ∈ V ∧ t ∈ r

def JumpRow (N D L V W : ZFSet.{u}) :=
  W ∈ N ∧ IsFunc D L W ∧ ∀ i ∈ D, ∀ r ∈ L, pair i r ∈ V →
    ∀ t ∈ L, pair i t ∈ W ↔ Next N r t

def Selected (D W S T : ZFSet.{u}) := ∀ t, t ∈ T ↔ ∃ i ∈ D, i ∈ S ∧ pair i t ∈ W

theorem RegularRow.unbounded (h : RegularRow N D L V) : Unbounded N L := by
  intro t ht
  obtain ⟨i,hi,r,hr,e,htr⟩ := h.2.2 t ht
  exact ⟨r,hr,htr,(h.2.1 i hi r hr e).2.1⟩

variable {A : Type (u+1)} {c : Env N A} {d l v : A → ZFSet.{u}}

include U

def Test.row (hd : Slot c d) (hl : Slot c l) (hv : Slot c v) :
    Test c (fun w => RegularRow N (d w) (l w) (v w)) :=
  (Test.func U hd hl hv).and ((Test.every U hd (Test.every U hl.up
    ((Test.edge U Slot.new.up Slot.new hv.up.up).imp
      ((Test.mem hd.up.up Slot.new).and (Test.regular U Slot.new))))).and
    (Test.every U hl (Test.someIn U hd.up (Test.someIn U hl.up.up
      ((Test.edge U Slot.new.up Slot.new hv.up.up.up).and (Test.mem Slot.new.up.up Slot.new))))))

theorem Space.rows (hd : D ∈ N) (hl : L ∈ N) :
    ∃ R ∈ N, ∀ v, v ∈ R ↔ v ∈ N ∧ RegularRow N D L v := by
  obtain ⟨Q,hq,e⟩ := U.sequences hd hl
  have hv := two hd hl
  exact U.restrict hq hv (Test.row U (parameter hv 0) (parameter hv 1) input)
    (fun z hz h => (e _).mpr ⟨hz,h.1⟩)

theorem Space.jump (hd : D ∈ N) (hl : L ∈ N) (ho : OrdinalSet L)
    (ub : Unbounded N L) (hv : V ∈ N) (funV : IsFunc D L V) :
    ∃ W, JumpRow N D L V W := by
  have pars := (two hd hl).cons hv
  have d := parameter pars 1
  have l := parameter pars 2
  have v := parameter pars 0
  have test := Test.someIn U d (Test.someIn U l.up
    ((Test.pairIs U Slot.new.up Slot.new input.up.up).and
      (Test.someIn U l.up.up ((Test.edge U Slot.new.up.up Slot.new v.up.up.up).and
        (Test.next U Slot.new Slot.new.up)))))
  obtain ⟨W,hw,e⟩ := select U (U.prod hd hl) pars test
  have iffW (i : ZFSet.{u}) (hi : i ∈ D) (r : ZFSet.{u}) (hr : r ∈ L) (ir : pair i r ∈ V)
      (t : ZFSet.{u}) (ht : t ∈ L) : pair i t ∈ W ↔ Next N r t := by
    rw [e]
    change _ ∧ (∃ a ∈ D, ∃ b ∈ L, pair i t = pair a b ∧
      ∃ y ∈ L, pair a y ∈ V ∧ Next N y b) ↔ _
    constructor
    · rintro ⟨_,a,_,b,_,eq,y,_,iy,k⟩
      obtain ⟨rfl,rfl⟩ := pair_inj.mp eq
      rwa [(funV.2 i hi).unique ir iy]
    · exact fun k => ⟨pair_mem_prod.mpr ⟨hi,ht⟩,i,hi,t,ht,rfl,r,hr,ir,k⟩
  refine ⟨W,hw,⟨fun z hz => ((e z).mp hz).1,?_⟩,iffW⟩
  intro i hi
  obtain ⟨r,ir,_⟩ := funV.2 _ hi
  have hr := (pair_mem_prod.mp (funV.1 ir)).2
  obtain ⟨t,⟨ht,k⟩,uniq⟩ := ub.successor ho hr
  refine ⟨t,(iffW i hi r hr ir t ht).mpr k,?_⟩
  intro b hb
  have bl := (pair_mem_prod.mp ((e _).mp hb).1).2
  exact uniq b ⟨bl,(iffW i hi r hr ir b bl).mp hb⟩

theorem Space.selected (hd : D ∈ N) (hl : L ∈ N) (hw : W ∈ N) (wf : IsFunc D L W)
    (hs : S ∈ N) : ∃ T ∈ N, Selected D W S T := by
  have pars := (two hd hw).cons hs
  obtain ⟨T,ht,e⟩ := select U hl pars (Test.someIn U (parameter pars 1)
    ((Test.mem Slot.new (parameter pars 0).up).and
      (Test.edge U Slot.new input.up (parameter pars 2).up)))
  refine ⟨T,ht,fun t => (e t).trans ⟨fun h => h.2,fun h => ⟨?_,h⟩⟩⟩
  obtain ⟨i,_,_,k⟩ := h
  exact (pair_mem_prod.mp (wf.1 k)).2

structure Table (N D L V S T E J : ZFSet.{u}) : Prop where
  tau : JumpRow N D L V T
  eta : JumpRow N D L T E
  selected : J ∈ N ∧ Selected D T S J

theorem Space.tables (hd : D ∈ N) (hl : L ∈ N) (ho : OrdinalSet L)
    (hv : V ∈ N) (row : RegularRow N D L V) (hs : S ∈ N) :
    ∃ T E J, Table N D L V S T E J := by
  obtain ⟨T,t⟩ := U.jump hd hl ho row.unbounded hv row.1
  obtain ⟨E,e⟩ := U.jump hd hl ho row.unbounded t.1 t.2.1
  obtain ⟨J,hj,j⟩ := U.selected hd hl t.1 t.2.1 hs
  exact ⟨T,E,J,⟨t,e,hj,j⟩⟩

end MixedBV.Ground.Relative
end
