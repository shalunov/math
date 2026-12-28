import EntryAntichains1634

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000
noncomputable section
namespace IU1634.Internal
open IUActualGroundForcing ZFSet MixedBV.Ground MixedBV.Ground.Relative
universe u
variable {M l : ZFSet.{u}}

variable (B : Ground M l) {P : InternalForcing M} {G : Set P.Conditions}
    {a b c t I X Y T : ZFSet.{u}}

include B in
theorem filter_in_extension (g : Generic P G) :
    ∃ H ∈ extension P G, ∀ x, x ∈ H ↔ ∃ p ∈ G, p.val = x := by
  let F := relation P.carrier P.carrier (fun x y => x = y)
  have fm : F ∈ M := B.rel P.carrier_mem P.carrier_mem (by internal_def)
  obtain ⟨σ,s⟩ := read_set P B.axioms P.carrier_mem fm
  refine ⟨_,reads_mem P s,fun x => ?_⟩
  rw [s.2.2 g]
  constructor
  · rintro ⟨_,p,u,l⟩
    exact ⟨_,u,(rel_mem.mp l).2.2.symm⟩
  rintro ⟨p,u,rfl⟩
  exact ⟨p.property,p,u,rel_mem.mpr ⟨p.property,p.property,rfl⟩⟩

def SubsetRead (I H x S : ZFSet.{u}) := ∀ n ∈ I, n ∈ x ↔ ∃ q ∈ H, pair n q ∈ S

theorem coded_sets_le (U : Space M) (hx : Pow M I X) (hy : Y ∈ M) (hk : c ∈ M)
    (hw : I ∈ M) (ord : OrdinalSet c) (k : Below M Y c) (ht : T ∈ M)
    (all : ∀ x ∈ X, ∃ y ∈ Y, SubsetRead I T x y) : Below M X c := by
  have w := two ht hw
  have v := (w.cons hy).cons hx.1
  have lm : relation X Y (SubsetRead I T) ∈ M := relation_mem U hx.1 hy w
    (Test.every U (parameter v 3).up.up ((Test.mem Slot.new Slot.new.up.up).iff
      (Test.someIn U (parameter v 2).up.up.up (Test.edge U Slot.new.up Slot.new Slot.new.up.up))))
  refine least_index U hx.1 hy hk ord k lm ?_ ?_
  · intro x a
    obtain ⟨y,b,h⟩ := all _ a
    exact ⟨_,b,rel_mem.mpr ⟨a,b,h⟩⟩
  intro x x' y u v
  obtain ⟨a,_,e⟩ := rel_mem.mp u
  obtain ⟨a',_,e'⟩ := rel_mem.mp v
  have same (n) (l : n ∈ I) := (e n l).trans (e' n l).symm
  exact ZFSet.ext fun n => ⟨fun m => (same n (((hx.2 _).mp a).2 m)).mp m,
    fun m => (same n (((hx.2 _).mp a').2 m)).mpr m⟩

include B in
theorem Chain.power_bound (h : Chain P b) (v : StepBound M b c) (r : AtMost M c P.carrier)
    (i : AtMost M b I) (g : Generic P G) (w : Pow (extension P G) I X) :
    Below (extension P G) X c := by
  have t := (i.up B v).times B r (v.square B)
  obtain ⟨Y,ym,⟨F,fm,f⟩,all⟩ := v.small_sets B t.1 t.2 v.base.mem (B.idBound v.base.mem)
  obtain ⟨T,tm,k⟩ := filter_in_extension B g
  have inc := stock_in_extension P g B.axioms.basic
  apply coded_sets_le (generic_space B.axioms g) w (inc ym) (inc v.mem)
    (inc i.1) v.next.2.1.1 ⟨F,inc fm,f⟩ tm
  intro x u
  obtain ⟨σ,m,n,rfl⟩ := (mem_extension P G x).mp ((w.2 x).mp u).1
  obtain ⟨H,e⟩ := entries_exist B P i.1 m n
  obtain ⟨D,dm,d,s,q⟩ := e.nice B v h i.2
  refine ⟨_,all _ dm d s,fun j a => (q g j a).trans ⟨?_,?_⟩⟩
  · exact fun ⟨p,b,l⟩ => ⟨_,(k _).mpr ⟨p,b,rfl⟩,l⟩
  rintro ⟨y,r,e⟩
  obtain ⟨p,b,rfl⟩ := (k _).mp r
  exact ⟨p,b,e⟩

include B in
theorem plain_upper (v : Levels M l a b c t) (D : Plain M a b c)
    {G : Set D.full.Conditions} (g : Generic D.full G) (p : Pow (extension D.full G) a X) :
    Below (extension D.full G) X c :=
  (plain_chain B v D).power_bound B (v.steps B).2.2 (plain_size B v D)
    ((v.steps B).2.1.smaller B) g p

end IU1634.Internal
