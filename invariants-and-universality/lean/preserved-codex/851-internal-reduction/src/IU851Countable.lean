import IU851Kappa

open IU16410 IU823FO
noncomputable section
namespace IU851
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 1800000
set_option maxRecDepth 3000

/-- The i-th stage consists of points missed by some set of index < i. -/
theorem missed_stages (Y s : M.obj) :
    ∃ t, GraphOn M M.omega t ∧ ∀ i : N M, ∀ y,
      M.mem y (read M t i.v) ↔ M.mem y Y ∧
        ∃ j : N M, j < i ∧ ¬ M.mem y (read M s j.v) := by
  let F (x : M.obj) := Cut M Y fun y =>
    ∃ j : N M, M.mem j.v x ∧ ¬ M.mem y (read M s j.v)
  have spec (x y : M.obj) : M.mem y (F x) ↔ M.mem y Y ∧
      ∃ j : N M, M.mem j.v x ∧ ¬ M.mem y (read M s j.v) := by
    apply cut_spec
    fo
  have d : V (base M) F := by
    unfold F Cut
    apply V.pick (V.const M.empty)
    fo
  obtain ⟨t,g⟩ := replace M.omega ((V.root M).ord d)
  have v (x : M.obj) (hx : M.mem x M.omega) : read M t x = F x :=
    graph_read (P:=fun x => M.mem x M.omega) (g:=F) g hx rfl
  refine ⟨t,fun z => (g z).trans ?_,fun i y => ?_⟩
  · exact exists_congr fun x => and_congr_right fun h => by rw [v x h]
  · rw [v i.v i.ok]
    exact spec i.v y

/-- Closure of W under arbitrary model-indexed countable intersections.
The witnesses form an actual set in M, with no ambient enumeration. -/
theorem countably_complete {Y W : M.obj} (ad : AD M) (h : Ultra M Y W)
    (s : M.obj) (hs : Seq M (fun A => M.mem A W) s) :
    ∃ A, M.mem A W ∧ ∀ y, M.mem y A ↔ ∀ i : N M, M.mem y (read M s i.v) := by
  obtain ⟨t,g,v⟩ := missed_stages (M:=M) Y s
  have sub (i : N M) : M.sub (read M t i.v) Y := fun y a => ((v i y).mp a).1
  have inc : Increasing M t := by
    intro i j ij y a
    obtain ⟨b,k,d,e⟩ := (v i y).mp a
    exact (v j y).mpr ⟨b,k,tll d ij,e⟩
  obtain ⟨B,b⟩ := sep Y (p:=fun y => ∃ i : N M, ¬ M.mem y (read M s i.v)) (by fo)
  have un : Unites M t B := by
    intro y
    rw [b]
    constructor
    · rintro ⟨a,i,n⟩
      exact ⟨S i,(v _ y).mpr ⟨a,i,IU823FO.next i,n⟩⟩
    · rintro ⟨i,e⟩
      obtain ⟨a,j,_,n⟩ := (v i y).mp e
      exact ⟨a,j,n⟩
  have small (i : N M) : ¬ M.mem (read M t i.v) W := by
    apply D.ind (r:=fun i => ¬ M.mem (read M t i.v) W) _ _ _ i
    · fo
    · intro l
      obtain ⟨y,u,_⟩ := choices h l h.top
      obtain ⟨_,j,d,_⟩ := (v 0 y).mp u
      exact lt0 j d
    intro k ih l
    have u := h.inter _ _ l (hs.2 k)
    apply ih
    refine h.up _ _ u ?_ (sub k)
    intro y e
    obtain ⟨a,c⟩ := (mem_meet _ _ _).mp e
    obtain ⟨d,j,lt,n⟩ := (v _ y).mp a
    rcases ltS.mp lt with rfl|lt
    · exact (n c).elim
    · exact (v _ y).mpr ⟨d,j,lt,n⟩
  have neg : ¬ M.mem B W := by
    intro l
    obtain ⟨i,a⟩ := (membership_continuous ad h ⟨g,sub⟩ inc un).mp l
    exact small i a
  refine ⟨_,(h.decide B (fun y a => ((b y).mp a).1)).resolve_left neg,fun y => ?_⟩
  rw [mem_compl,b]
  constructor
  · exact fun e i => Classical.byContradiction fun n => e.2 ⟨e.1,i,n⟩
  · exact fun e => ⟨(M.power_spec Y _).mp (h.typed _ (hs.2 0)) y (e 0),
      fun u => u.2.elim fun i n => n (e i)⟩

#print axioms countably_complete
end IU851
