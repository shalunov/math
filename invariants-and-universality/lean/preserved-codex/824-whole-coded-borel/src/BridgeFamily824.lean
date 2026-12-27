import BridgeBound824
import G8111Graphs
import XorOpen824
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3000000
open IU16410 IU823FO IU821FO IU8111 IU8111DC.TreeGame
namespace Brief824.Degree
universe u
variable {M : Model.{u}} (h : ZF M.toSets)
variable {Γ : Type u} {C : Ctx M Γ} {x : Γ → M.obj} {k : Γ → N M}

def markedPrefix (U : Real M) (j : N M) (s : M.obj) :=
  ∃ w, Mark U j w ∧ wordLength s (lo w) ∧ InCyl (streamReal M s) w

theorem markedPrefixD (U : Real M) (j : Num C k) (s : V C x) :
    D C (fun t => markedPrefix U (k t) (x t)) := by
  apply D.exN
  let w := Num.norm (V.last C)
  exact (markD (RV.const U) j.up w).and
    ((wordLengthD s.up w.lo).and (inCylD (streamRealD s.up) w))

include h
theorem donor_map {F : M.obj → M.obj} (v : V (base M) F) (X : M.obj) :
    ∃ G Y, M.Map G X Y ∧ ∀ i, M.mem i X → M.app G i = F i := by
  let G := draw M X F
  have r : Exact M X F G := draw_spec X v
  have e (x : M.obj) (m : M.mem x X) : M.app G x = F x := by
    apply h.application _ _ _ ((r _).mpr ⟨x,m,rfl⟩)
    intro z u
    obtain ⟨i,_,j⟩ := (r _).mp u
    obtain ⟨rfl,a⟩ := h.ordered_inj j
    exact a
  refine ⟨G,M.sUnion (M.sUnion G),⟨?_,?_⟩,e⟩
  · intro z m
    obtain ⟨x,a,t⟩ := (r _).mp m
    exact ⟨x,a,by rw [e _ a]; exact t⟩
  · intro x m
    rw [e _ m]
    have p : M.atPair G x (F x) := (r _).mpr ⟨x,m,rfl⟩
    exact ⟨h.bound p,p⟩

theorem mark_bank (U : Real M) :
    ∃ F Y, M.Map F M.omega Y ∧ ∀ i : N M, markGraph U i (M.app F i.v) := by
  obtain ⟨H,e⟩ := Game.finite_domain h
  let F := fun x => Chart.part M H (markedPrefix U (asN M x))
  have v : V (base M) F :=
    partD (P:=fun x => markedPrefix U (asN M x)) (V.const H)
      (markedPrefixD U (Num.norm (V.root M)).up (V.last _))
  obtain ⟨G,Y,m,b⟩ := donor_map h v M.omega
  refine ⟨G,Y,m,?_⟩
  intro i
  rw [b _ i.ok]
  simp only [F,asN_v]
  intro s n ms
  have a : M.mem s H := (e s).mpr ⟨⟨_,n.ok⟩,ms⟩
  rw [Chart.part_spec (markedPrefixD U (Num.const i) (V.root M)),and_iff_right a]
  simp only [markedPrefix,length_map_iff h ms]

theorem donor_open_family (U : Real M) :
    ∃ p, code M.toSets p ∧ ∀ (a : Real M) (i : N M),
      (eval M.toSets p (graphOf (bit a)) (graphOf (bit a)) i.v ↔ OpenAt U i a) := by
  obtain ⟨F,Y,m,t⟩ := mark_bank h U
  obtain ⟨p,b,d⟩ := open_family_code h m
  exact ⟨p,b,fun a i => (d _ _ (bit_graph_real h a) i.ok).trans (markGraph_read h (t i) a)⟩

theorem donor_open_event (U : Real M) (j : N M) :
    ∃ p, code M.toSets p ∧ ∀ a : Real M,
      (event M.toSets p (graphOf (bit a)) ↔ OpenAt U j a) := by
  obtain ⟨V,g⟩ := make_markGraph h U j
  obtain ⟨p,b,d⟩ := open_event_code h V
  exact ⟨p,b,fun a => (d _ (bit_graph_real h a)).trans (markGraph_read h g a)⟩
end Brief824.Degree
