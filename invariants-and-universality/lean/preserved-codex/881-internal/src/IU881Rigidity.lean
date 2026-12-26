import IU881Commutes
/-! Counterexamples to rigidity force conflicting conull sections of
one genuine internal test. No ambient event regularity enters here. -/
open IU16410 IU823FO Classical
noncomputable section
namespace IU881
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 1800000
set_option maxRecDepth 3000

variable {Γ : Type u} {A : Ctx M Γ} {f g h : Γ → M.obj}
  {r s : Γ → Real M} {i : Γ → N M}


theorem no_false_from_U {I a U : M.obj} (u : ultra M (degrees M) U)
    (h : RK M (degrees M) U (source M I) (outer M I a)) :
    ¬ Fair M (fun _ => False) := by
  obtain ⟨f,_,e⟩ := h
  intro bad
  apply u.2.2.1
  apply (e _ (fun _ hx => (M.empty_spec _ hx).elim)).mpr
  exact (mem_outer _ _ _).mpr ⟨pull_sub _ _ _,zeroTape M,fun _ _ =>
    bad.mono (fun _ he => he.elim)⟩

theorem martin_decides_from_U {U : M.obj} (u : ultra M (degrees M) U)
    (h : RK M (degrees M) (martin M) (degrees M) U) {B}
    (hb : M.sub B (degrees M)) :
    M.mem B (martin M) ∨ M.mem (co M (degrees M) B) (martin M) := by
  obtain ⟨g,hg,e⟩ := h
  rw [e _ hb,e _ (co_sub _ _),pull_co hg]
  exact u.2.2.2.2.2 _ (pull_sub _ _ _)

theorem escape_set {U : M.obj} (u : ultra M (degrees M) U)
    (h : RK M (degrees M) (martin M) (degrees M) U) (ne : U ≠ martin M) :
    ∃ B, M.mem B U ∧ M.mem (co M (degrees M) B) (martin M) := by
  apply Classical.byContradiction; intro k
  apply ne; apply M.ext; intro B
  constructor
  · intro hb
    have q := (M.power_spec _ _).mp (u.1 _ hb)
    exact (martin_decides_from_U u h q).resolve_right fun hc => k ⟨_,hb,hc⟩
  · intro hb
    have q := ((mem_martin _).mp hb).1
    apply (u.2.2.2.2.2 B q).resolve_right
    intro hc
    apply k
    refine ⟨_,hc,?_⟩
    have d : co M (degrees M) (co M (degrees M) B) = B := by
      apply M.ext; intro x
      rw [mem_co,mem_co]
      constructor
      · intro a; exact Classical.byContradiction fun hn => a.2 ⟨a.1,hn⟩
      · exact fun p => ⟨q _ p,fun v => v.2 p⟩
    exact (show M.mem (co M (degrees M) (co M (degrees M) B)) (martin M) by rwa [d])

theorem escape {I a U f : M.obj} (u : ultra M (degrees M) U)
    (h : RK M (degrees M) (martin M) (degrees M) U) (ne : U ≠ martin M)
    (law : ∀ B, M.sub B (degrees M) →
      (M.mem B U ↔ M.mem (pull M (source M I) f B) (outer M I a))) :
    ∃ r : Real M, cones M fun d =>
      Fair M fun z => ¬ below M (degree r) (output M I a f d z) := by
  obtain ⟨B,hB,hc⟩ := escape_set u h ne
  obtain ⟨r,hr⟩ := ((mem_martin _).mp hc).2
  have l := (law _ ((M.power_spec _ _).mp (u.1 _ hB))).mp hB
  obtain ⟨b,hb⟩ := ((mem_outer _ _ _).mp l).2
  refine ⟨r,b,fun x hx => (hb _ hx).mono fun z hz he => ?_⟩
  have v : M.mem (output M I a f (degree x) z) B := ((mem_pull _ _ _ _).mp hz).2
  obtain ⟨_,y,_,ey,_⟩ := show below M (degree r) (output M I a f (degree x) z) from he
  rw [ey] at v he
  exact ((mem_co _ _ _).mp (hr _ ((below_deg _ _).mp he))).2 v

theorem composite_dominates (ad : AD M) {I a U f g : M.obj}
    (hf : Maps M (source M I) (degrees M) f)
    (hf' : ∀ B, M.sub B (degrees M) →
      (M.mem B U ↔ M.mem (pull M (source M I) f B) (outer M I a)))
    (hg : Maps M (degrees M) (degrees M) g)
    (hg' : ∀ B, M.sub B (degrees M) →
      (M.mem B (martin M) ↔ M.mem (pull M (degrees M) g B) U)) :
    cones M fun d => Fair M fun z => below M d (read M g (output M I a f d z)) := by
  let t := fun p => read M g (read M f p)
  have dt : V (base M) t := by unfold t; fo
  have ht := maps_graph dt (X:=source M I) (Y:=degrees M) (fun p hp => hg.2 _ (hf.2 p hp))
  have h := leading_dominates (a:=a) ad ht (fun B hB => by
    rw [pull_push hf,hg' _ hB,hf' _ (pull_sub _ _ _)])
  obtain ⟨c,hc⟩ := h
  refine ⟨c,fun x hx => (hc _ hx).mono fun z hz => ?_⟩
  unfold output at hz
  rw [rd_graph dt (in_cross (in_degrees x) (vector_in I a z))] at hz
  exact hz

/-- Both inequalities concern one and the same value of f. -/
def conflict (M : Model.{u}) (g d y : M.obj) :=
  ¬ below M d y ∧ below M d (read M g y)

theorem conflictD (g : M.obj) (hd : V A f) (hy : V A h) :
    D A (fun x => conflict M g (f x) (h x)) :=
  (belowD hd hy).neg.and (belowD hd ((V.const _).rd hy))

theorem conflict_cone (ad : AD M) {I a U f g : M.obj}
    (u : ultra M (degrees M) U) (ne : U ≠ martin M)
    (hf : Maps M (source M I) (degrees M) f)
    (hf' : ∀ B, M.sub B (degrees M) →
      (M.mem B U ↔ M.mem (pull M (source M I) f B) (outer M I a)))
    (hg : Maps M (degrees M) (degrees M) g)
    (hg' : ∀ B, M.sub B (degrees M) →
      (M.mem B (martin M) ↔ M.mem (pull M (degrees M) g B) U)) :
    cones M fun d => Fair M fun z => conflict M g d (output M I a f d z) := by
  obtain ⟨r,hr⟩ := escape u ⟨g,hg,hg'⟩ ne hf'
  obtain ⟨c,hc⟩ := cones_inter hr (composite_dominates ad hf hf' hg hg')
  refine ⟨join r c,fun x hx => ?_⟩
  obtain ⟨p,q⟩ := hc x ((join_r _ _).trans hx)
  exact (p.inter q).mono (fun _ h => ⟨fun k => h.1 (below_trans
    ((below_deg _ _).mpr ((join_l _ _).trans hx)) k),h.2⟩)

/-- In particular the leading-domination case of the printed rigidity
clause has no further assumptions. -/
theorem rigidity_dominating {I a U f : M.obj}
    (u : ultra M (degrees M) U) (h : RK M (degrees M) (martin M) (degrees M) U)
    (hf : Maps M (source M I) (degrees M) f)
    (law : ∀ B, M.sub B (degrees M) →
      (M.mem B U ↔ M.mem (pull M (source M I) f B) (outer M I a)))
    (wins : dominates M I a f) : U = martin M := by
  apply Classical.byContradiction; intro ne
  obtain ⟨r,hr⟩ := escape u h ne law
  obtain ⟨c,hc⟩ := cones_inter hr wins
  obtain ⟨p,q⟩ := hc (join r c) (join_r _ _)
  exact no_false_from_U u ⟨f,hf,law⟩ ((p.inter q).mono fun _ hz =>
    hz.1 (below_trans ((below_deg _ _).mpr (join_l _ _)) hz.2))
end IU881
