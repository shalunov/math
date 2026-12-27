import IU891Projection

/-! Actual single-row images and the two-row joint law, retaining
both original block and within-block indices. -/
open IU16410 IU823FO IU881 Classical
open IU882 (Ultra Big big_congr)
noncomputable section
namespace IU891.Ordered
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ} {n i j k : N M}
variable {p x y B C E : M.obj}
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 6000


variable {w : Table M} {I a J b s t : M.obj}

def position (w : Table M) (n i : N M) (s : M.obj) :=
  graphOn M (tuples w n) (fun q => read M (read M q i.v) s)

theorem position_read (h : At w n p) (i : N M) (s : M.obj) :
    read M (position w n i s) p = read M (read M p i.v) s :=
  rd_graph (((V.root M).rd (V.const _)).rd (V.const _)) ((mem_tuples w _ _).mpr h)

theorem slot_mem (r : RandomAt w i I a) (hs : M.mem s I) (hx : M.mem x (space w i)) :
    M.mem (read M x s) (degrees M) :=
  ((mem_vectors I x).mp (r.domain ▸ hx)).2 s hs

theorem position_maps (l : i < n) (r : RandomAt w i I a) (hs : M.mem s I) :
    Maps M (tuples w n) (degrees M) (position w n i s) :=
  maps_graph (((V.root M).rd (V.const _)).rd (V.const _))
    (fun _ h => slot_mem r hs (((mem_tuples w _ _).mp h).2 i l))

def rowLaw (w : Table M) (i : N M) (s : M.obj) :=
  IU881.cut M (M.power (degrees M))
    (fun B => Big M (law w i) (fun x => M.mem (read M x s) B))

theorem row_specification (w : Table M) (i : N M) (s B : M.obj) :
    M.mem B (rowLaw w i s) ↔ M.sub B (degrees M) ∧
      Big M (law w i) (fun x => M.mem (read M x s) B) := by
  rw [rowLaw,mem_cut _ (IU882.dBig _ (((V.last (base M)).rd (V.const _)).mem (V.root M).up)),
    M.power_spec]

theorem represented_row (v : Valid w n) (l : i < n) (r : RandomAt w i I a)
    (hs : M.mem s I) (h : M.sub B (degrees M)) :
    M.mem B (rowLaw w i s) ↔
      Fair M (fun z => M.mem (degree (join (param M a s) (row M z (asN M s)))) B) := by
  rw [row_specification,and_iff_right h,
    coins_event v l r (((V.root M).rd (V.const s)).mem (V.const B))]
  apply fair_congr
  intro z
  rw [vector_get a z hs]
  rfl

theorem row_ultra (v : Valid w n) (l : i < n) (r : RandomAt w i I a)
    (hs : M.mem s I) : Ultra M (degrees M) (rowLaw w i s) := by
  have u := (v i l).2
  let g := graphOn M (space w i) (fun x => read M x s)
  have d := (V.root M).rd (V.const s)
  have m : IU882.Maps M (space w i) (degrees M) g :=
    maps_graph d (fun _ hx => slot_mem r hs hx)
  obtain ⟨L,p,h⟩ := IU882.push_along u m
  have e : rowLaw w i s = L := by
    apply M.ext
    intro B
    have q := IU882.big_pull u p m h ((V.root M).mem (V.const B))
    have t (y) (hy : M.mem y (space w i)) : read M g y = read M y s := rd_graph d hy
    have a' := q.trans (big_congr (q:=fun y => M.mem (read M y s) B) u
      (fun y hy => by rw [t y hy]))
    rw [row_specification,← a']
    exact ⟨fun b => (p.big_iff b.1).mp b.2,fun b => ⟨p.sub b,(p.big_iff (p.sub b)).mpr b⟩⟩
  rwa [e]

theorem row_eval (v : Valid w n) (l : i < n) (r : RandomAt w i I a)
    (hs : M.mem s I) {P : M.obj → Prop} (d : D (base M) P) :
    Big M (rowLaw w i s) P ↔ Big M (law w i) (fun x => P (read M x s)) := by
  obtain ⟨L,m⟩ := sep (degrees M) d
  have p := row_ultra v l r hs
  have h : M.sub L (degrees M) := fun _ hx => ((m _).mp hx).1
  rw [big_congr (q:=fun x => M.mem x L) p (fun _ hx => ((m _).trans (and_iff_right hx)).symm),
    p.big_iff h,row_specification,and_iff_right h]
  exact big_congr (v i l).2 fun _ hx => (m _).trans (and_iff_right (slot_mem r hs hx))

theorem position_law (v : Valid w n) (l : i < n) (r : RandomAt w i I a)
    (hs : M.mem s I) :
    Realizes M (tuples w n) (wordLaw w n) (degrees M) (rowLaw w i s) (position w n i s) := by
  refine ⟨oldUltra (wordUltra v),oldUltra (row_ultra v l r hs),position_maps l r hs,?_⟩
  intro B h
  rw [row_specification,and_iff_right h,wordLaw,mem_suffix,and_iff_right (pull_sub _ _ _)]
  symm
  apply single_at v l ((((V.root M).rd (V.const _)).rd (V.const _)).mem (V.const _))
  intro q hq
  rw [mem_pull,and_iff_right ((mem_tuples w _ _).mpr hq),position_read hq]

/-- There can be arbitrarily many intervening factors. The two actual
image laws are independent in their original outer-to-inner order. -/
theorem separated (v : Valid w n) (l : i < j) (h : j < n)
    (r : RandomAt w i I a) (u : RandomAt w j J b) (hs : M.mem s I) (ht : M.mem t J)
    (B : M.obj) :
    Big M (wordLaw w n) (fun q => M.mem (M.ordered
      (read M (position w n i s) q) (read M (position w n j t) q)) B) ↔
    Big M (rowLaw w i s) (fun d => Big M (rowLaw w j t) (fun e => M.mem (M.ordered d e) B)) := by
  let P := fun q => M.mem (M.ordered
    (read M (position w n i s) q) (read M (position w n j t) q)) B
  have d : D (base M) P := by unfold P; fo
  rw [read_event v d]
  apply Iff.trans (pair_at v l h
    (P:=fun x y => M.mem (M.ordered (read M x s) (read M y t)) B)
    (fun f g => ((f.rd (V.const _)).ord (g.rd (V.const _))).mem (V.const _)) (by
      intro q hq
      rw [mem_cut _ d,and_iff_right ((mem_tuples w _ _).mpr hq)]
      unfold P
      rw [position_read hq,position_read hq]))
  rw [row_eval v (trans l h) r hs (IU882.dBig _ (((V.root M).up.ord (V.last _)).mem (V.const _)))]
  exact big_congr (v i (trans l h)).2 fun _ _ =>
    (row_eval v h u ht (((V.const _).ord (V.root _)).mem (V.const _))).symm

/-- Two entries of the same block are sampled using its one fair tape.
This identity does not interchange any category or measure quantifiers. -/
theorem common_tape (v : Valid w n) (h : i < n) (r : RandomAt w i I a)
    (hs : M.mem s I) (ht : M.mem t I) (B : M.obj) :
    Big M (wordLaw w n) (fun q => M.mem (M.ordered
      (read M (position w n i s) q) (read M (position w n i t) q)) B) ↔
    Fair M (fun z => M.mem (M.ordered
      (degree (join (param M a s) (row M z (asN M s))))
      (degree (join (param M a t) (row M z (asN M t))))) B) := by
  let P := fun q => M.mem (M.ordered
    (read M (position w n i s) q) (read M (position w n i t) q)) B
  have d : D (base M) P := by unfold P; fo
  let R := fun x => M.mem (M.ordered (read M x s) (read M x t)) B
  have e : D (base M) R := by unfold R; fo
  rw [read_event v d]
  apply Iff.trans (single_at v h (P:=R) (by unfold R; fo) (by
    intro q hq
    rw [mem_cut _ d,and_iff_right ((mem_tuples w _ _).mpr hq)]
    unfold P R
    rw [position_read hq,position_read hq]))
  rw [coins_event v h r e]
  apply fair_congr
  intro z
  unfold R
  rw [vector_get a z hs,vector_get a z ht]
  rfl

end IU891.Ordered
