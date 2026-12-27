import IU881FlipBank
open IU16410 IU823FO Classical
noncomputable section
namespace IU881.Freeze
open IU821FO IU862.Native.Arithmetic IU862.Native.Iteration IU862.Native.Iteration.Raw IU862.Native.Bridge
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 6200000
set_option maxRecDepth 6400
variable {G B μ ν E X Y Z F L R T U H : M.obj} {p x : Real M} {a n w k : N M} {Dset : M.obj}
         {Γ : Type u} {A : Ctx M Γ} {i j : Γ → N M} {y : Γ → Real M} {f g : Γ → M.obj}
variable (d : HistoryData M) {b : N M}
variable {W P Q : Real M → M.obj}
open IU222FO.CertifiedRecoding

/-- Index zero is the fixed default off the common live pair. On the
pair the singleton selected here contains the least genuine index. -/
def flipIndex (n : N M) (z : Real M) :=
  if M.mem z.v (flipCore d n) then IU823FO.pick 0 (fun j => leastIndex d n j z) else 0

theorem flipIndexV (n : N M) (v : RV A y) : Num A (fun t => flipIndex d n (y t)) :=
  Num.cond (v.v.mem (V.const _))
    (Num.pick (r:=fun t j => leastIndex d n j (y t))
      (least_index_code d n (Num.norm (V.last A)) v.up)) (Num.const _)

theorem flip_index_core (n : N M) (z : Real M) (h : M.mem z.v (flipCore d n)) :
    leastIndex d n (flipIndex d n z) z := by
  obtain ⟨j,e,u⟩ := least_core d n z h
  rw [flipIndex,ite_eq_left h,pick_spec (p:=fun i => leastIndex d n i z) e u]
  exact e

theorem flip_index_iff (n j : N M) (z : Real M) :
    flipIndex d n z = j ↔ (M.mem z.v (flipCore d n) ∧ leastIndex d n j z) ∨
      (¬ M.mem z.v (flipCore d n) ∧ 0 = j) := by
  by_cases h : M.mem z.v (flipCore d n)
  · have e := flip_index_core d n z h
    exact ⟨fun a => .inl ⟨h,a ▸ e⟩,fun a => Machine.Smallest.eq e
      (a.resolve_right (fun b => b.1 h)).2⟩
  simp [flipIndex,h]

theorem flip_index_test (n j : N M) : BTest M (fun z => flipIndex d n z = j) := by
  have c := test_mem (flip_core_borel d n)
  exact ((c.conj (least_index_borel d n j)).disj (c.neg.conj (test_const M (0 = j)))).of_iff
    (fun z => (flip_index_iff d n j z).symm)

def indexGraph (n : N M) :=
  graphOn M (IU882.C M) (fun z => (flipIndex d n (view M z)).v)

theorem index_graph (n : N M) :
    Maps M (IU882.C M) M.omega (indexGraph d n) ∧
    ∀ z : Real M, read M (indexGraph d n) z.v = (flipIndex d n z).v := by
  have t := (flipIndexV d n (RV.view (V.root M))).v
  refine ⟨maps_graph t (fun _ _ => N.ok _),fun z => ?_⟩
  rw [indexGraph,rd_graph t (show M.mem z.v (IU882.C M) from (M.power_spec _ _).mpr z.sub),view_eq]

def indexClass (n j : N M) := tapeSet M (fun z => flipIndex d n z = j)

def indexRoster (n : N M) := tapeRoster M (fun j z => flipIndex d n z = j)

theorem indexClassV (n : N M) (v : Num A i) : V A (fun t => indexClass d n (i t)) :=
  vcut (V.const _) ((flipIndexV d n (RV.view (V.last _))).eq v.up)

theorem index_mem (n j : N M) (z : Real M) :
    M.mem z.v (indexClass d n j) ↔ flipIndex d n z = j :=
  tapeSet_real (flip_index_test d n j).code z

theorem index_borel (n j : N M) : M.mem (indexClass d n j) (ActualBorel M) :=
  (flip_index_test d n j).borel

theorem index_roster (n : N M) :
    Maps M M.omega (ActualBorel M) (indexRoster d n) ∧
    (∀ j : N M, read M (indexRoster d n) j.v = indexClass d n j) ∧
    DisjointRoster M (indexRoster d n) ∧ RosterUnion M (indexRoster d n) = IU882.C M := by
  have a : tapeSequence M (fun j z => flipIndex d n z = j) := fun i v => (flipIndexV d n v).eq i
  obtain ⟨m,t,_⟩ := tape_roster a (index_borel d n)
  have r : ∀ j : N M, read M (indexRoster d n) j.v = indexClass d n j := t
  refine ⟨m,r,?_,?_⟩
  · rintro i j l t ⟨u,v⟩
    obtain ⟨z,rfl⟩ := (IU882.C_spec _).mp (((actualBorel_spec _).mp (m.2 _ i.ok)).1 _ u)
    rw [r,index_mem] at u v
    exact ne_of_lt l (u.symm.trans v)
  apply M.ext
  intro t
  rw [rosterUnion_spec]
  apply and_iff_left_of_imp
  intro h
  obtain ⟨z,rfl⟩ := (IU882.C_spec _).mp h
  exact ⟨flipIndex d n z,by rw [r,index_mem]⟩

end IU881.Freeze
