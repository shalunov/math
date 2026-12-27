import IU631Single
import IU622Horizontal
open IU16410 IU823FO
noncomputable section
namespace IU631FO
universe u
open Classical
set_option maxHeartbeats 4000000
set_option maxRecDepth 7100
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
variable {x y z : Γ → Real M} {i j k : Γ → N M}
variable {a b c d : Γ → M.obj}

namespace PairTest
open IU622F (Signal DenseAt cantor CantorDomain)
variable {U V W : N M} {R : Real M}


def merge (v u : N M) :=
  tab (cp (lo v) (lo u)) (fun i => if i < lo v then look v i else look u i)
theorem preMerge (v u : N M) : Pre v (merge v u) := by
  refine ⟨by rw [merge,lo_tab]; exact cpL _ _,?_⟩
  intro i hi
  rw [merge,look_tab (a:=fun j => if j < lo v then look v j else look u j)
    (graph_exists (by fw)) (tll hi (cpL _ (lo u))),ite_eq_left hi]

def reset (v : N M) (x : Real M) :=
  tape (fun i => if i < lo v then look v i else bit x i)

theorem resetRead (v : N M) (x : Real M) (n : N M) :
    bit (reset v x) n = bool (if n < lo v then look v n else bit x n) := by
  have d : Inside (fun i => if i < lo v then look v i else bit x i) := by
    apply graph_exists
    exact Num.cond ((Num.norm (V.root M)).lt (Num.const _))
      ((Num.const _).look (Num.norm (V.root M))) ((FnV.fixed (bitIn x)).call (Num.norm (V.root M)))
  exact d.bit_tape n

theorem resetFits (v : N M) (x : Real M) : Extends v (reset v x) :=
  fun i h => by rw [resetRead,ite_eq_left h]

theorem resetTail (v : N M) (x : Real M) : Tail (reset v x) x :=
  ⟨lo v,fun _ h => by rw [resetRead,ite_eq_right (nlt h),bit_bool]⟩

def Ensures (v w u : N M) :=
  ∀ i, i < lo w → (if i < lo v then look v i else look u i) = look w i ∧ i < lo u

theorem ensure (h : Ensures V W U) (u : Extends U R) : Extends W (reset V R) := by
  intro i l
  obtain ⟨a,b⟩ := h i l
  rw [resetRead,← a]
  split
  · rfl
  · rw [u i b]
    simp [IU823FO.bool,nz]

theorem extendRequest (h : Pre (merge V U) W) : Ensures V W (merge U W) := by
  intro i hi
  refine ⟨?_,by rw [merge,lo_tab]; exact tll hi (cpR _ _)⟩
  by_cases a : i < lo V
  · rw [ite_eq_left a]
    exact ((preMerge _ _).trans h).2 _ a
  rw [ite_eq_right a,merge,look_tab (a:=fun j => if j < lo U then look U j else look W j)
    (graph_exists (by fw)) (tll hi (cpR (lo U) _))]
  split
  · rename_i e
    have l : i < lo (merge V U) := by rw [merge,lo_tab]; exact tll e (cpR _ _)
    have r := h.2 i l
    rw [merge,look_tab (a:=fun j => if j < lo V then look V j else look U j)
      (graph_exists (by fw)) (tll e (cpR (lo V) _)),ite_eq_right a] at r
    exact r
  · rfl

def two (a b : N M) := tab (S 1) (fun i => if i = 0 then a else b)

theorem beforeOne {i : N M} (h : i < 1) : i = 0 :=
  (ltS.mp h).resolve_right (lt0 _)

theorem leftTwo (a b : N M) : look (two a b) 0 = a := by
  rw [two,look_tab (a:=fun i => if i = 0 then a else b) (graph_exists (by fw))
    (ltS.mpr (zle _)),ite_eq_left rfl]

theorem rightTwo (a b : N M) : look (two a b) 1 = b := by
  rw [two,look_tab (a:=fun i => if i = 0 then a else b) (graph_exists (by fw))
    (next _),ite_eq_right nz]

theorem preTwo {w a b : N M} (h : Pre (look w 0) a) (g : Pre (look w 1) b) :
    ∀ i, i < S (1 : N M) → Pre (look w i) (look (two a b) i) := by
  intro i e
  rcases ltS.mp e with rfl|u
  · rwa [rightTwo]
  · rwa [beforeOne u,leftTwo]

end PairTest
end IU631FO
