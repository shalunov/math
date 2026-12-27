import Lift224
open IU16410 IU823FO IU821FO Classical
noncomputable section
namespace Joined224
universe u
set_option maxHeartbeats 4200000
set_option maxRecDepth 6000
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
open IU221FO IU222FO IU222FO.Dyadic
variable {I G a e J H b d T U f K L r : M.obj}
variable {E o y F : M.obj}

theorem small_of_fin (fin : FiniteIn M F) : IU224.Small M F := by
  obtain ⟨n,k,p⟩ := fin
  let t := IU224.graph M n.v (read M k)
  have d := (V.const k).rd (V.root M)
  refine ⟨n,t,⟨?_,?_⟩,?_⟩
  · intro i hi
    unfold t; rw [IU224.lookup d hi]
    exact (p _).mpr ⟨⟨i,ord_sub n i hi⟩,hi,rfl⟩
  · intro z; unfold t
    rw [IU224.graph_iff _ d]
    exact exists_congr fun i => and_congr_right fun hi => by rw [IU224.lookup d hi]
  intro z hz
  obtain ⟨i,hi,rfl⟩ := (p _).mp hz
  exact ⟨i.v,hi,IU224.lookup d hi⟩

def screen (M : Model.{u}) (J K b F : M.obj) :=
  pick M.empty fun E => ∀ y, M.mem y E ↔ DegreesAt M F y ∧
    ∀ i, M.mem i F → Extend M J K b F i y

theorem screenV (J K b : M.obj) : V (base M) (screen M J K b) := by
  apply V.pick (r:=fun F E => ∀ y, M.mem y E ↔ DegreesAt M F y ∧
    ∀ i, M.mem i F → Extend M J K b F i y) (V.const _)
  unfold DegreesAt ArrayOf Extend erase single Good X IU222FO.row IU224.restrict IU224.graph
  repeat' first | with_reducible apply V.pick | with_reducible apply d_diff | fc1

theorem screen_mem (J K b F y : M.obj) :
    M.mem y (screen M J K b F) ↔ DegreesAt M F y ∧ ∀ i, M.mem i F → Extend M J K b F i y := by
  obtain ⟨Z,t⟩ := degree_domain M F
  obtain ⟨E,p⟩ := sep Z (p:=fun y => ∀ i, M.mem i F → Extend M J K b F i y)
    (by unfold Extend erase single Good X IU222FO.row IU224.restrict IU224.graph; repeat' first | with_reducible apply V.pick | with_reducible apply d_diff | fc1)
  let Q := fun E => ∀ y, M.mem y E ↔ DegreesAt M F y ∧ ∀ i, M.mem i F → Extend M J K b F i y
  exact IU224.unique (b:=M.empty) (P:=Q) ⟨E,fun x => by rw [p,t]⟩
    (fun _ _ h g => M.ext _ _ fun z => (h z).trans (g z).symm) y

theorem coded_tests (c : CountableIn M J) (K b H : M.obj) :
    ∃ S, IU224.Tests M J S ∧ ∀ o, M.mem o (IU224.orbits M J H) →
      (IU224.passes M S o ↔ ∀ y, M.mem y o → Passes M J K b y) := by
  let A := fun F => M.ordered F (screen M J K b F)
  have da : V (base M) A := (V.root _).ord (screenV J K b)
  obtain ⟨S,p⟩ := replace (heads M J) da
  have pair (F E) : M.atPair S F E ↔ Head M J F ∧ E = screen M J K b F := by
    rw [Sets.atPair,p]
    constructor
    · rintro ⟨L,h,t⟩
      obtain ⟨rfl,rfl⟩ := op_inj (M:=M) t
      exact ⟨(head_spec _ _ _).mp h,rfl⟩
    exact fun ⟨h,u⟩ => ⟨F,(head_spec _ _ _).mpr h,by rw [u]⟩
  refine ⟨S,⟨?_,?_⟩,fun o ho => ?_⟩
  · obtain ⟨g,v,h⟩ := heads_countable c
    let Q := fun n F => M.mem F (heads M J) ∧ read M g F = n
    let w := fun n => pick M.empty (Q n)
    have dw : V (base M) w := by apply V.pick (r:=Q) (V.const _); unfold Q; fo
    have u := (V.const (array M (heads M J) A)).rd dw
    refine ⟨array M M.omega (fun n => read M (array M (heads M J) A) (w n)),fun z hz => ?_⟩
    obtain ⟨F,hF,rfl⟩ := (p _).mp hz
    have a : w (read M g F) = F := pick_spec (p:=Q _) ⟨hF,rfl⟩ fun _ k =>
      h _ _ k.1 hF k.2
    exact ⟨⟨_,v _ hF⟩,(array_read (array_spec u) (v _ hF)).trans (by rw [a,array_read (array_spec da) hF])⟩
  · intro z hz
    obtain ⟨F,hF,rfl⟩ := (p _).mp hz
    have h := (head_spec _ _ _).mp hF
    exact ⟨F,_,rfl,h.1,small_of_fin h.2,fun _ k =>
      (IU224.maps_iff _ _ _).mpr (degMap.mp ((screen_mem _ _ _ _ _).mp k).1)⟩
  constructor
  · intro a y hy F h
    exact ((screen_mem _ _ _ _ _).mp (a _ _ ((pair _ _).mpr ⟨h,rfl⟩) y hy)).2
  intro a F E u y hy
  obtain ⟨h,rfl⟩ := (pair _ _).mp u
  obtain ⟨x,_,rfl⟩ := (IU224.orbits_mem _ _ _).mp ho
  exact (screen_mem _ _ _ _ _).mpr ⟨degMap.mpr (IU224.rest_maps h.1
    ((IU224.orbit_mem _ _ _ _).mp hy).1),a y hy F h⟩

end Joined224
