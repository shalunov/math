import CHBank

/-! The exact zero row and every trial from VTrials now give a
strict bound against arbitrary increasing matches of the entire input
rosters, before lifting through older words. -/
noncomputable section
open Equiv Function Filter Topology
namespace ToralAbC.Nested.Channel
open Symbolic Branch History Variable Scheduled Graded
open Feldman Spacer

namespace Bank
variable {n : ℕ} {a : Angle} {s : Pos} (B : Bank n a s)

def extendId (j : B.Out) (i : B.Ix) (k : ℕ) : Fin B.ranks :=
  B.idAt j ⟨k%B.cells,Nat.mod_lt _ B.cells_pos⟩ i

def topAt (i : B.Ix) (b : Fin s.val) :=
  (split (prior n) (B.F.oldCode b i)).2.val

theorem read_stream (j : B.Out) (i : B.Ix)
    (h : ∀ c, B.flipAt i (B.select j c i) = 0) (p : Fin (B.line j).length) :
    B.topAt i ((B.line j).get p) = stream (radix n) 1 (B.extendId j i) p.val := by
  let z : B.Col := Fin.cast (B.line_length j) p
  have he : (B.line j).get p = B.emit j z := List.get_ofFn _ _
  rw [he,topAt,emit,B.field]
  change (B.axis j z.divNat i z.modNat).val = _
  have hm : B.extendId j i (p.val / span (radix n) B.ranks 1) = B.idAt j z.divNat i :=
    congrArg (fun c => B.idAt j c i) (Fin.ext (Nat.mod_eq_of_lt z.divNat.isLt))
  erw [axis,h,toggle_zero,formula,stream,hm]
  rfl

theorem id_fields {j k : B.Out} {c d : B.Cell} {i u : B.Ix}
    (h : B.idAt j c i = B.idAt k d u) :
    i = u ∧ key (B.select j c i) = key (B.select k d u) ∧
      toggle (B.flipAt i (B.select j c i)) c = toggle (B.flipAt u (B.select k d u)) d := by
  obtain ⟨ha,hb⟩ := rank_inj h
  exact ⟨(Prod.mk.inj (finProdFinEquiv.injective ha)).1,
    (Prod.mk.inj (finProdFinEquiv.injective ha)).2,hb⟩

theorem probe_distance (a' : Fin (n+1)) :
    1 - 4/(radix n : ℝ) ≤ fbar (B.line 0) (B.line (trial n _ a')) := by
  let i : B.Ix := Fin.last B.F.r
  let j : B.Out := trial n _ a'
  have hf (x : B.Out) (c : B.Cell) : B.flipAt i (B.select x c i) = 0 :=
    ite_eq_right (lt_irrefl B.F.r)
  apply strict_distance (s:=radix n) (N:=B.ranks) (t:=1) ((by decide : 8 ≤ 4096).trans (big n))
    (by decide) B.cells_pos (B.line_length 0) (B.line_length j)
    (B.extendId 0 i) (B.extendId j i)
  intro p q he
  refine ⟨?_,?_⟩
  · rw [← B.read_stream 0 i (hf 0) p,← B.read_stream j i (hf j) q,he]
  · intro heq
    exact probe_key a' (Fin.last B.F.u) (B.id_fields heq).2.1.symm

theorem test_rows (T : Trees) (h : rank T (n+1) = B.F.u) (i : Fin (n+1)) :
    let input := fun j => fun d : Fin (B.F.u+1) =>
      code T (n+1) j (Fin.cast (congrArg (·+1) h.symm) d)
    1 - 4/(radix n : ℝ) ≤
      fbar (B.line (input (origin T n))) (B.line (input (probe T n i))) := by
  dsimp only
  simp only [origin,probe,apply_symm_apply]
  exact B.probe_distance i

end Bank

end ToralAbC.Nested.Channel
