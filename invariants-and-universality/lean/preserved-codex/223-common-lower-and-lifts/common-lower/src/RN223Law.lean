import RN223Family

/-! The actual law is an internal collection of sets of coded vectors.
In particular, equality of the objects transports arbitrary internal
tests, including the witness test over the complete degree space. -/
open IU16410 IU823FO.Machine IU222FO
open IU823FO hiding row
noncomputable section
namespace IU223FO
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 2400000
set_option maxRecDepth 4000
variable {Γ : Type u} {A : Ctx M Γ}
variable {I J F G i j k a Y W H r d U : M.obj}
variable {S₀ : M.obj}

def vector (M : Model.{u}) (I J a H r : M.obj) :=
  array M J (fun j => Output M I a (read M H j) r)

theorem d_vector {l k b h s : Γ → M.obj}
    (u : V A l) (v : V A k) (w : V A b) (q : V A h) (z : V A s) :
    V A (fun t => vector M (l t) (k t) (b t) (h t) (s t)) := by
  apply V.pick (r:=fun t => ArrayOf M (k t)
    (fun j => Output M (l t) (b t) (read M (h t) j) (s t))) (V.const _)
  unfold ArrayOf Output; rn223

theorem vector_at (hj : M.mem j J) (I a H r : M.obj) :
    read M (vector M I J a H r) j = Output M I a (read M H j) r :=
  array_read (array_spec (f:=fun j => Output M I a (read M H j) r) (by unfold Output; rn223)) hj

theorem typed (f : Family M I J H) (a r : M.obj) :
    DegreesAt M J (vector M I J a H r) := by
  refine ⟨canonical (f:=fun j => Output M I a (read M H j) r) (by unfold Output; rn223),?_⟩
  intro j hj
  rw [vector_at hj]
  exact f _ hj _ (draw_degrees _ _ _ _)

def LawSet (M : Model.{u}) (I J a H E : M.obj) :=
  M.sub E (tupleBound M J) ∧ Typical M I (fun r => M.mem (vector M I J a H r) E)

def law (M : Model.{u}) (I J a H : M.obj) :=
  pick M.empty (fun L => ∀ E, M.mem E L ↔ LawSet M I J a H E)

theorem law_spec (M : Model.{u}) (I J a H E : M.obj) :
    M.mem E (law M I J a H) ↔ LawSet M I J a H E := by
  obtain ⟨t,h⟩ := sep (M.power (tupleBound M J)) (p:=fun E =>
    Typical M I (fun r => M.mem (vector M I J a H r) E))
    (by repeat' first | with_reducible apply d_vector | rn1)
  have k : ∀ b, M.mem b t ↔ LawSet M I J a H b :=
    fun b => (h _).trans (and_congr_left (fun _ => M.power_spec _ _))
  rw [law,pick_spec k (fun _ e => M.ext _ _ fun z => (e z).trans (k z).symm)]
  exact k _

theorem test_law (f : Family M I J H) (a : M.obj) {P : M.obj → Prop} {E : M.obj}
    (t : ∀ z, M.mem z E ↔ M.mem z (tupleBound M J) ∧ P z) :
    M.mem E (law M I J a H) ↔ Typical M I (fun r => P (vector M I J a H r)) := by
  rw [law_spec,LawSet,and_iff_right (show M.sub E (tupleBound M J) from fun z h => ((t _).mp h).1)]
  exact typical_congr fun r _ => (t _).trans (and_iff_right (tuple_bound (typed f a r)))

theorem same_tests {I' b H' : M.obj} (f : Family M I J H) (g : Family M I' J H')
    (e : law M I J a H = law M I' J b H') (P : M.obj → Prop) (d : D (base M) P) :
    Typical M I (fun r => P (vector M I J a H r)) ↔
    Typical M I' (fun r => P (vector M I' J b H' r)) := by
  obtain ⟨E,t⟩ := sep (tupleBound M J) d
  rw [← test_law f a t,← test_law g b t,e]

theorem d_lower {x y : Γ → M.obj} (h : V A x) (k : V A y) :
    D A (fun t => Lower M (x t) (y t)) := by
  unfold Lower
  rn223

theorem equal_constants {I' b H' : M.obj} (f : Family M I J H) (g : Family M I' J H')
    (e : law M I J a H = law M I' J b H') (hj : M.mem j J) (d : M.obj) :
    C M I a (read M H j) d ↔ C M I' b (read M H' j) d := by
  have t := same_tests f g e (fun z => ¬ Lower M d (read M z j))
    (by repeat' first | with_reducible apply d_lower | rn1)
  simp only [vector_at hj] at t
  rw [C,C,pos_iff,pos_iff,t]

def Witness (M : Model.{u}) (I a H U z : M.obj) :=
  ∃ d, (∃ x : Real M, d = degree x) ∧
    (∀ j, M.mem j U → Lower M d (read M z j)) ∧
    ¬ ∀ j, M.mem j U → C M I a (read M H j) d

theorem see (sub : M.sub U J) (I a H r : M.obj) :
    Witness M I a H U (vector M I J a H r) ↔ Common M I a H U r := by
  unfold Witness Common
  apply exists_congr
  intro d
  apply and_congr_right
  intro _
  refine and_congr ?_ Iff.rfl
  apply forall_congr'
  intro j
  apply forall_congr'
  intro hj
  rw [vector_at (sub j hj)]

theorem common_tests {I' b H' : M.obj} (f : Family M I J H) (g : Family M I' J H')
    (e : law M I J a H = law M I' J b H') (sub : M.sub U J) :
    Typical M I (Common M I a H U) ↔ Typical M I' (Common M I' b H' U) := by
  have t := same_tests f g e (Witness M I a H U)
    (by unfold Witness C Positive Output; repeat' first | with_reducible apply d_lower | rn1)
  refine (typical_congr (fun r _ => (see sub I a H r).symm)).trans (t.trans ?_)
  apply typical_congr
  intro r _
  apply Iff.trans _ (see sub I' b H' r)
  unfold Witness
  apply exists_congr
  intro d
  apply and_congr_right
  intro _
  apply and_congr_right
  intro _
  apply not_congr
  apply forall_congr'
  intro j
  apply forall_congr'
  intro hj
  exact equal_constants f g e (sub j hj) d

theorem read_pattern (ad : AD M) (sec : Sections M)
    (c : CountableIn M I) (q : CountableIn M J)
    (f : Family M I J H) (s : Supports M I J a H S₀)
    (sub : M.sub U J) (ne : ∃ j, M.mem j U) :
    Overlap M S₀ U ↔ Typical M I (Common M I a H U) := by
  have t := simultaneous ad sec c q f s
  constructor
  · exact fun h => t.imp fun _ _ v => (nerve_at s v sub ne).mp h
  · intro h
    obtain ⟨_,_,v,b⟩ := witness c (typical_pair t h)
    exact (nerve_at s v sub ne).mpr b

theorem same_nerve (ad : AD M) (sec : Sections M) {I' b H' T : M.obj}
    (c : CountableIn M I) (c' : CountableIn M I') (q : CountableIn M J)
    (f : Family M I J H) (g : Family M I' J H')
    (s : Supports M I J a H S₀) (t : Supports M I' J b H' T)
    (e : law M I J a H = law M I' J b H') (sub : M.sub U J) (ne : ∃ j, M.mem j U) :
    Overlap M S₀ U ↔ Overlap M T U :=
  (read_pattern ad sec c q f s sub ne).trans
    ((common_tests f g e sub).trans (read_pattern ad sec c' q g t sub ne).symm)

end IU223FO
