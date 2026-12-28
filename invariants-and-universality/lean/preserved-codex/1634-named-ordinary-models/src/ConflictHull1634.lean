import ConflictChoice1634

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000
noncomputable section
namespace IU1634.Internal
open IUActualGroundForcing ZFSet MixedBV.Ground MixedBV.Ground.Relative
universe u
variable {M l : ZFSet.{u}}

variable (B : Ground M l) {a X Y L N F D Z : ZFSet.{u}}
  (v : StepBound M omega a) (h : Conflicting M X Y L N)
  (f : Avoider M X Y L F)

def Expands (M X Y F L Z a : ZFSet.{u}) :=
  ∀ i ∈ a, ∀ x ∈ X, pair i x ∈ Z ↔
    ∃ y ∈ Panel M Y F (PastRows M X Z i), pair y x ∈ L

include B v h f in
theorem expansion : ∃ Z ∈ M, Expands M X Y F L Z a := by
  have fm := f.mem
  have lm := h.positive
  have ym := h.labels.1
  have w := B.nat
  obtain ⟨V,p⟩ := B.space.power h.literals
  let d := fun D x => ∃ y ∈ M, y ∈ Y ∧ Sample M F D y ∧ pair y x ∈ L
  have r : relation V X d ∈ M := B.rel p.1 h.literals
    (by unfold d Sample Width Coding; internal_def)
  obtain ⟨Z,zm,g⟩ := B.cumulative v.mem v.next.2.1.1 h.literals r
  refine ⟨Z,zm,fun i j x k => ?_⟩
  have m := B.past h.literals zm (B.transitive v.mem j)
  have t := (p.2 _).mpr ⟨m,fun _ z => (mem_sep.mp z).1⟩
  rw [g i j x k,rel_mem]
  refine ⟨fun ⟨_,_,y,_,u,b,l⟩ => ⟨y,mem_sep.mpr ⟨u,b⟩,l⟩,?_⟩
  rintro ⟨y,u,l⟩
  obtain ⟨a,b⟩ := mem_sep.mp u
  exact ⟨t,k,_,B.transitive ym a,a,b,l⟩

include B v h f in
theorem expansion_bound (rank : Ranked M (prod X a)) (zm : Z ∈ M)
    (d : Expands M X Y F L Z a) : Below M (PastRows M X Z a) a := by
  have o := v.next.2.1.1
  have w := v.square B
  have x := h.literals
  let R := fun i => ∃ A ∈ M, A ⊆ X ∧ Below M A a ∧ ∀ r ∈ X, pair i r ∈ Z → r ∈ A
  refine v.row_bound B x rank zm v.mem (fun _ e => e) (byOrdinal (C := R) o ?_)
  intro i j ih
  have im := B.transitive v.mem j
  have pm := B.past x zm im
  have k := v.row_bound B x rank zm im (fun _ t => o.1 _ j _ t) ih
  obtain ⟨hm,hk⟩ := f.panel B v h.labels.1 pm k
  have lm := h.positive
  let H := Panel M Y F (PastRows M X Z i)
  let A := ZFSet.sep (fun r => ∃ y ∈ M, y ∈ H ∧ pair y r ∈ L) X
  have am : A ∈ M := B.sep x (by internal_def)
  have s : A ⊆ X := fun _ u => (mem_sep.mp u).1
  refine ⟨A,am,s,w.union B x hm lm rank hk ?_ am s ?_,?_⟩
  · intro y u
    obtain ⟨D,m,t,b,l⟩ := h.width _ (mem_sep.mp u).1
    exact ⟨D,m,t,B.compose m v.mem b (w.omega_le B),l⟩
  · intro r u
    obtain ⟨_,y,_,p,q⟩ := mem_sep.mp u
    exact ⟨y,p,q⟩
  intro r t p
  obtain ⟨y,u,l⟩ := (d i j r t).mp p
  exact mem_sep.mpr ⟨t,y,B.transitive hm u,u,l⟩

end IU1634.Internal
