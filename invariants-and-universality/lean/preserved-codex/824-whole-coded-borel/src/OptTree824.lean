import OptCover824
import Project824
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3500000
set_option maxRecDepth 5000
open IU16410 IU823FO IU821FO IU8111
noncomputable section
namespace IU824Pick
open Classical
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ} {i j : Γ → N M} {x y : Γ → Real M}

open IU8111DC IU8111DC.Project

def hull (G : M.obj) (w : N M) := OpenAt (entry M G w) 0
def nextOpen (r : Real M) (G : M.obj) (w : N M) (a : Real M) :=
  nodes r a w ∧ ∃ i, hull G (child w i) a
def outside (r : Real M) (G : M.obj) (w : N M) (a : Real M) :=
  hull G w a ∧ ¬nextOpen r G w a
def start (M : Model.{u}) (G : M.obj) (E : Real M) (k : N M) (a : Real M) :=
  hull G (nilW M) a ∧ ¬OpenAt E k a

variable {G : M.obj} {r : Real M} {k w : N M}
theorem hullD (G : M.obj) (d : Num A i) (a : RV A x) :
    D A (fun t => hull G (i t) (x t)) :=
  openD (entryD (V.const _) d) (Num.const _) a

theorem nextD (r : Real M) (G : M.obj) (d : Num A i) (a : RV A x) :
    D A (fun t => nextOpen r G (i t) (x t)) := by
  apply D.and (nodesD (RV.const r) a d)
  apply D.exN
  exact hullD G (childD d.up (Num.norm (V.last _))) a.up

theorem nextO : Overt (nextOpen r G w) := by
  rintro a ⟨u,i,h⟩
  obtain ⟨n,t⟩ := openO _ _ a h
  exact ⟨plus (lo w) n,fun b e =>
    ⟨(nodes_agree (e.mono (leP _ _))).mp u,i,t b (e.mono (leQ _ _))⟩⟩

def fibre (r : Real M) (w : N M) (a : Real M) := alive r a w

theorem price_loss (v : ∀ w, Optimal (contains (fibre r) w) (price k w) (entry M G w)) :
    Thin (outside r G w) (price k w) := by
  obtain ⟨B,u,f⟩ := shrink (entry M G w) 0 0 (P:=nextOpen r G w)
    (fun a => nextD _ _ (Num.const w) a) nextO
  have c : contains (fibre r) w B := by
    intro a l
    obtain ⟨i,t⟩ := alive_child.mp l
    exact (f a).mpr ⟨(v w).1 a l,alive_node l,i,(v _).1 a t⟩
  exact (approximate_thin (v w) c u).sub fun a h =>
    ⟨h.1,fun b => h.2 ((f a).mp b).2⟩

/-- The defects of all internal nodes, including nonstandard nodes,
    fit in a single open set of the specified budget. -/
theorem envelopes (ac : SequenceChoice M) (r : Real M) (k : N M) :
    ∃ (G : M.obj) (E : Real M), Bound E k ∧
      (∀ w a, alive r a w → hull G w a) ∧
      ∀ a, ¬OpenAt E k a → ∀ w, hull G w a → nextOpen r G w a := by
  obtain ⟨G,v⟩ := covers ac (F:=fibre r) (fun i a => aliveD (RV.const _) a i) k
  obtain ⟨E,b,e⟩ := collect ac (F:=outside r G)
    (fun i a => (hullD G i a).and (nextD r G i a).neg) (fun _ => price_loss v)
  exact ⟨G,E,b,fun w => (v w).1,fun a no w m => not_not.mp fun z => no (e w a ⟨m,z⟩)⟩
end IU824Pick
