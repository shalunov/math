import DDComplete
import DGShare

/-! Recover an actual odd action from a dense family of displacements.
No preferred raw or translated address is prescribed. -/
noncomputable section
open Equiv Function Filter Topology
namespace ToralAbC.Nested.Descent.Dual
open Symbolic Branch History Variable Scheduled Graded
open Feldman Spacer Channel DualGauge

variable (T : Trees) {n t : ℕ} {a : Angle} {s : Pos} (B : Channel.Bank n a s)

theorem score_weaken {j k : B.Out} {c : B.Cell} {i : B.Ix}
    {P Q : B.Col → B.Col → Prop} (h : localScore T B j k c i P)
    (he : ∀ x y, x.divNat = c → P x y → Q x y) : localScore T B j k c i Q := by
  obtain ⟨l,f,d,r,E,v,u,g,h₁,h₂,h₃⟩ := h
  refine ⟨l,f,d,r,E,v,u,g,h₁,h₂,?_⟩
  intro x
  refine ⟨he _ _ ?_ (h₃ x).1,(h₃ x).2⟩
  exact congrArg Prod.fst (finProdFinEquiv.symm_apply_apply (c,_))

def compared (h : t+1 ≤ B.F.r) (j k : B.Out) (c : B.Cell) :=
  ∃ d : B.Cell, c ≠ d ∧ ∀ i : Fin (t+1),
    localScore T B j k c (i.castLE (h.trans (Nat.le_succ _))) (fun _ y => y.divNat = d)

theorem dense_evidence (h : t+1 ≤ B.F.r) (j k : B.Out)
    (hG : 3 ≤ B.F.groups.val) (F : Finset B.Cell) (hf : 6*F.card < B.cells)
    (hc : ∀ c, c ∉ F → compared T B h j k c) :
    evidence T B h j k (fun _ _ => True) := by
  obtain ⟨c,hc₀,_,_,hs⟩ := useful_mode B hG F hf hc false
  obtain ⟨d,hd₁,w,hdw,ht⟩ := useful_mode B hG F hf hc true
  refine ⟨fun i => ⟨c,hc₀,score_weaken T B (hs i) (fun _ _ _ _ => trivial)⟩,
    ⟨d,hd₁,score_weaken T B (ht (Fin.last t)) (fun _ _ _ _ => trivial)⟩,
    d,score_weaken T B (ht (Fin.last t)) ?_⟩
  intro x y hx hy
  exact ⟨fun he => hdw (hx.symm.trans (he.trans hy)),trivial⟩

theorem dense_action (h : t+1 ≤ B.F.r) (hn : t ≤ n+1) (j k : B.Out)
    (hG : 3 ≤ B.F.groups.val) (F : Finset B.Cell) (hf : 6*F.card < B.cells)
    (hc : ∀ c, c ∉ F → compared T B h j k c) :
    let h' := (h.trans (Nat.le_succ B.F.r)).trans B.F.grid.wide
    ∃ g, present T n t g ∧ parity g = 1 ∧ trim h' k = act T (n+1) (t+1) g (trim h' j) := by
  have hw := dense_evidence T B h j k hG F hf hc
  obtain ⟨g,hg,he⟩ := obtain_action T B h hn hw
  exact ⟨g,hg,(cell_read T B h hg he hw).1,he⟩

end ToralAbC.Nested.Descent.Dual
