import IU881Law

/-! The law and the literal single-coordinate map in the membership model.
All events below, including preimages of arbitrary degree sets, are objects of M. -/
open IU16410 IU823FO IU881 Classical
noncomputable section
namespace IU873
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 1400000
set_option maxRecDepth 3500

def translated (b : Real M) :=
  cut M (M.power (degrees M)) fun B =>
    Fair M (fun z => M.mem (degree (join b z)) B)

def ImageLaw (I a H : M.obj) (b : Real M) :=
  Maps M (vectors M I) (degrees M) H ∧
  ∀ B, M.sub B (degrees M) →
    (M.mem (pull M (vectors M I) H B) (coins M I a) ↔ M.mem B (translated b))

theorem mem_translated (b : Real M) (B : M.obj) :
    M.mem B (translated b) ↔
    M.sub B (degrees M) ∧ Fair M (fun z => M.mem (degree (join b z)) B) := by
  have d : D (base M) (fun A => Fair M (fun z => M.mem (degree (join b z)) A)) := by
    apply fairD
    intro Δ C l t h v
    exact (V.degree (joinV (RV.const b) v)).mem ((V.root M).pull h)
  unfold translated
  rw [mem_cut _ d,M.power_spec]

def output (I a H : M.obj) (z : Real M) := read M H (vector M I a z)

theorem output_mem {I a H : M.obj} (h : Maps M (vectors M I) (degrees M) H)
    (z : Real M) : M.mem (output I a H z) (degrees M) :=
  h.2 _ (vector_in _ _ _)

theorem mem_image (I a H B : M.obj) :
    M.mem (pull M (vectors M I) H B) (coins M I a) ↔
      Fair M (fun z => M.mem (output I a H z) B) := by
  have e : (fun z => M.mem (vector M I a z) (pull M (vectors M I) H B)) =
      (fun z => M.mem (output I a H z) B) := by
    funext z
    exact propext ((mem_pull _ _ _ _).trans (and_iff_right (vector_in I a z)))
  rw [mem_coins,and_iff_right (pull_sub _ _ _),e]

theorem image_iff (I a H : M.obj) (b : Real M) :
    ImageLaw I a H b ↔ Maps M (vectors M I) (degrees M) H ∧
    ∀ B, M.sub B (degrees M) →
      (Fair M (fun z => M.mem (output I a H z) B) ↔
       Fair M (fun z => M.mem (degree (join b z)) B)) := by
  unfold ImageLaw
  apply and_congr_right
  intro _
  exact forall_congr' fun B => forall_congr' fun h => by
    rw [mem_image,mem_translated,and_iff_right h]

def single (b : Real M) := graphOn M (1 : N M).v (fun _ => b.v)

def atZero (M : Model.{u}) := graphOn M (vectors M (1 : N M).v)
  fun v => read M v (0 : N M).v

theorem single_lists (b : Real M) : lists M (1 : N M).v (single b) :=
  ⟨.inr (1 : N M).ok, maps_graph (V.const b.v) (fun _ _ => (M.power_spec _ _).mpr b.sub)⟩

theorem zero_mem (M : Model.{u}) : M.mem (0 : N M).v (1 : N M).v := next (0 : N M)

theorem atZero_maps (M : Model.{u}) :
    Maps M (vectors M (1 : N M).v) (degrees M) (atZero M) :=
  maps_graph ((V.root M).rd (V.const _)) fun v h =>
    ((mem_vectors _ v).mp h).2 _ (zero_mem M)

theorem atZero_read {v : M.obj} (hv : M.mem v (vectors M (1 : N M).v)) :
    read M (atZero M) v = read M v (0 : N M).v :=
  rd_graph ((V.root M).rd (V.const _)) hv

theorem single_output (b z : Real M) :
    output (1 : N M).v (single b) (atZero M) z = degree (join b (row M z 0)) := by
  unfold output
  rw [atZero_read (vector_in _ _ _),vector_get _ _ (zero_mem M),asN_v]
  unfold single
  rw [rd_graph (V.const b.v) (zero_mem M),view_eq]

theorem single_pull (b : Real M) (B : M.obj) :
    M.mem (pull M (vectors M (1 : N M).v) (atZero M) B)
      (coins M (1 : N M).v (single b)) ↔
    Fair M (fun z => M.mem (degree (join b (row M z 0))) B) := by
  rw [mem_image]
  simp only [single_output]

end IU873
