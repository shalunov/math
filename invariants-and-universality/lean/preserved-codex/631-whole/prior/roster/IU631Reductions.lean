import IU631Stages
open IU16410 IU823FO
noncomputable section
namespace IU631FO
universe u
open Classical
set_option maxHeartbeats 1400000
set_option maxRecDepth 3200
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
variable {x y z : Γ → Real M} {i j k : Γ → N M}
variable {a b c d : Γ → M.obj}

variable {G κ B W : M.obj} {Z : Real M}

def runCell (j v i b : N M) :=
  if hi v = 0 then b else cell (pred (hi v)) (cp j b) i

def atRow (M : Model.{u}) (G : M.obj) (j : N M) (x : Real M) (i : N M) :=
  runCell j (program M G i) i (bit x (lo (program M G i)))

def row (M : Model.{u}) (G : M.obj) (j : N M) (x : Real M) := tape (atRow M G j x)

theorem rowNum (G : M.obj) (hj : Num A j) (hx : RV A x) (hi : Num A i) :
    Num A (fun a => atRow M G (j a) (x a) (i a)) := by
  have v := (FnV.fixed (programIn M G)).call hi
  unfold atRow runCell cell
  wordsM
  all_goals exact v

theorem rowV (G : M.obj) (hj : Num A j) (hx : RV A x) :
    RV A (fun a => row M G (j a) (x a)) :=
  FnV.tape (t:=fun a => atRow M G (j a) (x a))
    (rowNum G hj.up hx.up (Num.norm (V.last _)))

theorem readRow (G : M.obj) (j : N M) (x : Real M) (i : N M) :
    bit (row M G j x) i = atRow M G j x i := by
  have h : Inside (atRow M G j x) :=
    graph_exists (rowNum G (Num.const j) (RV.const x) (Num.norm (V.root M)))
  rw [row,h.bit_tape]
  unfold atRow runCell cell
  split
  · exact bit_bool _ _
  · exact boolId _

theorem markBit (u : Joint M κ B W Z G) (j : N M) (x : Real M) (n : N M) :
    bit (row M G j x) (marker M G n) = bit x n := by
  rw [readRow,atRow,markRead u,lo_cp,runCell,hi_cp,ite_eq_left rfl]

theorem injective (u : Joint M κ B W Z G) (j : N M) {x y : Real M}
    (h : row M G j x = row M G j y) : x = y :=
  Real.by_bit fun n => by rw [← markBit u j x n,← markBit u j y n,h]

theorem reduction (u : Joint M κ B W Z G) (j : N M) (x y : Real M) :
    Tail (row M G j x) (row M G j y) ↔ Tail x y := by
  constructor
  · rintro ⟨n,h⟩
    refine ⟨n,fun i hi => ?_⟩
    have e := h _ (ll hi (markLarge u i))
    rwa [markBit u,markBit u] at e
  · rintro ⟨n,h⟩
    refine ⟨lo (stages M G n),fun i hi => ?_⟩
    rw [readRow,readRow,atRow,atRow,h _ (late u hi)]

/-- Continuity on the model's topology, including nonstandard prefix lengths. -/
theorem rowContinuous (u : Joint M κ B W Z G) (j n : N M) :
    ∀ x y : Real M, (∀ i, i < n → bit x i = bit y i) →
      ∀ i, i < n → bit (row M G j x) i = bit (row M G j y) i := by
  intro x y h i hi
  have e : lo (program M G i) < n := by
    have a : i < lo (stages M G (S i)) := tll (next i) ((stageChain u).size _)
    have step (t) : i < lo (stages M G t) → lo (program M G i) < t := by
      apply D.ind (r:=fun t => i < lo (stages M G t) → lo (program M G i) < t) _ _ _ t
      · have pr := (stageChain u).internal
        obtain ⟨g,eg⟩ := pr.repr
        rw [eg]; fd
      · intro v
        have z : stages M G 0 = 0 := iter_zero _ (advances M G)
        rw [z,lo_zero] at v
        exact (lt0 _ v).elim
      · intro t ih v
        rcases split_lt i (lo (stages M G t)) with l|l
        · exact ltS.mpr (.inr (ih l))
        · rw [width] at v
          rcases ltS.mp v with k|k
          · rw [k,markRead u,lo_cp]; exact next _
          · rw [bankRead u l k,lo_cp]; exact next _
    exact tll (step _ a) (Sle.mpr hi)
  rw [readRow,readRow,atRow,atRow,h _ e]

def images (M : Model.{u}) (G : M.obj) (x : Real M) :=
  tape (fun k => bit (row M G (lo (lo k)) (col x (lo k))) (hi k))

theorem imagesIn (G : M.obj) (x : Real M) :
    Inside (fun k => bit (row M G (lo (lo k)) (col x (lo k))) (hi k)) := by
  apply graph_exists
  apply bitNum
  · apply rowV
    · fd
    · roster
  · fd

theorem imagesAt (G : M.obj) (x : Real M) (s i : N M) :
    bit (images M G x) (cp s i) = bit (row M G (lo s) (col x s)) i := by
  rw [images,(imagesIn _ _).bit_tape,lo_cp,hi_cp,bit_bool]

theorem imageCol (G : M.obj) (x : Real M) (s : N M) :
    col (images M G x) s = row M G (lo s) (col x s) :=
  Real.by_bit fun i => (atCol _ _ _).trans (imagesAt G x s i)

end IU631FO
