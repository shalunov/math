import BridgeWords824
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3000000
open IU16410 IU823FO IU821FO
namespace Brief824.Degree
universe u
variable {M : Model.{u}} (h : ZF M.toSets) {U : Real M} {j : N M} {T : M.obj}

/-- Decode every marked natural cylinder as an actual finite binary graph.
Different names of the same word may generate the same graph. -/
def markGraph (U : Real M) (j : N M) (T : M.obj) :=
  ∀ (s : M.obj) (n : N M), M.Map s n.v M.two →
    (M.mem s T ↔ ∃ w, Mark U j w ∧ n = lo w ∧ InCyl (streamReal M s) w)

include h
theorem make_markGraph (U : Real M) (j : N M) : ∃ T, markGraph U j T := by
  obtain ⟨H,e⟩ := Game.finite_domain h
  let P := fun s : M.obj => ∃ w, Mark U j w ∧ wordLength s (lo w) ∧ InCyl (streamReal M s) w
  have d : D (base M) P := by
    apply D.exN
    let w := Num.norm (V.last (base M))
    let s := (V.root M).up
    exact (markD (RV.const U) (Num.const j) w).and
      ((wordLengthD s w.lo).and (inCylD (streamRealD s) w))
  obtain ⟨T,t⟩ := sep H d
  refine ⟨T,?_⟩
  intro s n m
  have a : M.mem s H := (e _).mpr ⟨⟨_,n.ok⟩,m⟩
  rw [t,and_iff_right a]
  simp only [P,length_map_iff h m]

theorem markGraph_read (g : markGraph U j T) (a : Real M) :
    openCover M.toSets T (graphOf (bit a)) ↔ OpenAt U j a := by
  constructor
  · rintro ⟨s,k,u,nk,m,b⟩
    let n : N M := ⟨k,nk⟩
    obtain ⟨w,v,e,t⟩ := (g s n m).mp u
    refine ⟨w,v,t.transfer ?_⟩
    rw [← e]
    exact fun i li => ((agrees_word h a (n:=n) m).mpr b i li).symm
  · rintro ⟨w,v,c⟩
    obtain ⟨s,m,b⟩ := Game.initial h (bit_graph_real h a) ⟨_,(lo w).ok⟩
    exact ⟨s,_,(g s (lo w) m).mpr ⟨w,v,rfl,c.transfer ((agrees_word h a (n:=lo w) m).mpr b)⟩,
      (lo w).ok,m,b⟩

theorem markGraph_hit (g : markGraph U j T) {n : N M} {s : M.obj}
    (b : covered M.toSets T n.v s) : Hit U j n (wordIndex n s) := by
  obtain ⟨a,t,k,u,l,nk,m,p⟩ := b
  let r : N M := ⟨k,nk⟩
  obtain ⟨w,v,e,t'⟩ := (g t r m).mp u
  have i : r ≤ n := ltS.mp l
  refine ⟨streamReal M s,rfl,w,e ▸ i,v,t'.transfer ?_⟩
  rw [← e]
  intro z o
  exact N.ext ((streamReal_map h m z o).trans
    ((p z.v o).symm.trans (streamReal_map h a z (tll o i)).symm))

theorem word_hits (U : Real M) (j n : N M) :
    ∃ B, ∀ s, M.mem s B ↔ M.Map s n.v M.two ∧ Hit U j n (wordIndex n s) := by
  obtain ⟨L,d⟩ := level_exists h n.ok
  obtain ⟨B,b⟩ := sep L
    (hitD (RV.const U) (Num.const j) (Num.const n) (wordIndexD (Num.const n) (V.root M)))
  exact ⟨B,fun s => (b s).trans (and_congr_left' (d s))⟩
end Brief824.Degree
