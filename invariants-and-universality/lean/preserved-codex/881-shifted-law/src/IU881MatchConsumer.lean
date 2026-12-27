import IU881Independent
/-! Choose the first captured row internally. The construction does
not select a family of reals or a family of external cone bases. -/
open IU16410 IU823FO Classical
noncomputable section
namespace IU881.Shift
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 2400000
set_option maxRecDepth 4000

variable {Γ : Type u} {A : Ctx M Γ} {f g h : Γ → M.obj}
  {r s : Γ → Real M} {i j : Γ → N M}
variable {P Q R X Y O t w u v : M.obj} {k n m l : N M}
variable {I J a b σ F c d j₀ i₀ j₁ : M.obj}


open IU823FO.Machine

def position (M : Model.{u}) (I a F j : M.obj) :=
  pick (0 : N M) (Smallest (fun n => captures M I a F j n.v))

theorem positionN (I a F : M.obj) (v : V A f) :
    Num A fun x => position M I a F (f x) := by
  apply Num.pick
  unfold Smallest
  repeat' first | with_reducible apply capturesD | fs881

theorem position_spec (ia : lists M I a) (u : ∃ i, captures M I a F j₀ i) :
    captures M I a F j₀ (position M I a F j₀).v := by
  obtain ⟨i,h⟩ := u
  obtain ⟨n,w⟩ := least (P:=fun m => captures M I a F j₀ m.v)
    (capturesD _ _ _ (V.const _) (Num.norm (V.root M)).v)
    ⟨⟨i,index_nat ia _ h.1⟩,h⟩
  unfold position
  rw [pick_spec w (fun _ t => Smallest.eq t w)]
  exact w.1

theorem choose_positions (ia : lists M I a)
    (all : ∀ j, M.mem j J → ∃ i, captures M I a F j i) :
    ∃ σ, Maps M J I σ ∧ ∀ j, M.mem j J → captures M I a F j (read M σ j) := by
  have v := (positionN I a F (V.root M)).v
  refine ⟨_,maps_graph v (fun _ h => (position_spec ia (all _ h)).1),fun j hj => ?_⟩
  rw [rd_graph v hj]
  exact position_spec ia (all _ hj)

/-- A failure to match is forced down to one nonconstant inner map,
one translated random real computing a fixed new real almost surely,
or an unbounded common lower degree for two independent rows. -/
theorem analyze_missing (ad : AD M) (m : missing M) :
    lostRow M ∨ newConstant M ∨ commonLower M := by
  obtain ⟨I,a,J,b,ia,jb,_,_,no,F,hf,law,_,rand⟩ := m
  by_cases l : lostRow M
  · exact .inl l
  by_cases n : newConstant M
  · exact .inr (.inl n)
  by_cases u : commonLower M
  · exact .inr (.inr u)
  have all (j) (hj : M.mem j J) :=
    (capture_or_loss ad ia hf hj (rand j hj).1).resolve_right l
  obtain ⟨σ,g,sel⟩ := choose_positions ia all
  apply False.elim
  apply no
  refine ⟨σ,g,fun j k hj hk e => ?_,fun j hj => ?_⟩
  · apply Classical.byContradiction
    intro ne
    have h := sel j hj
    rw [e] at h
    exact u (duplicate_row jb hf law h (sel k hk) hj hk ne)
  · exact (parameter_or_constant hf law (sel j hj) hj).resolve_right n

end IU881.Shift
