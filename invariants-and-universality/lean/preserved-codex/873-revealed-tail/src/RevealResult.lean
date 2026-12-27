import RevealIndex
/-! InvariantChoice.tex 3698–3711, conditional revealed-tail paragraph.
Predictor correctness on this core is the input, with no measure assertion. -/
open IU16410 IU823FO IU821FO Classical
noncomputable section
namespace IURevealed
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 4200000
set_option maxRecDepth 4800
variable {Γ : Type u} {A : Ctx M Γ}
variable {i j k l : Γ → N M} {x y z : Γ → Real M} {f g : Γ → M.obj}
variable {P G B : M.obj} {C : Real M} {m d r : N M}

open IU823FO.Machine (Smallest)

/-- I indexes marked occurrences. R exactly inverts (observation,index).
W reads the predicted prefix after any internal number of additional digits. -/
def Recovery (G B P : M.obj) (m r d : N M) (I R W : M.obj) :=
  Tables G B P r d I R W ∧
  (∀ x y i, OnCore B x i → Rel G x y →
    i < m ∧ ∃ k a : N M,
      Smallest (Tail P r d x y i) k ∧ a = cp i (cp k (priorWord r d x k)) ∧
      read M I (mark x i) = a.v ∧ read M R (mark y a) = mark x i ∧
      (∀ j, read M W (mark y (cp a j)) = (priorWord r d x (plus k j)).v)) ∧
  (∀ x y i a, M.mem (M.ordered (mark y a) (mark x i)) R ↔
      Rel G x y ∧ M.mem (M.ordered (mark x i) a.v) I) ∧
  (∀ y, ∃ J, FibreInjection G B I y J) ∧
  ∀ x z y i j, OnCore B x i → OnCore B z j → Rel G x y → Rel G z y →
    read M I (mark x i) = read M I (mark z j) → x = z ∧ i = j

theorem revealed_tail (hd : 0 < d) (g : Borel G C) (b : Core B m)
    (p : Predictor P m r d)
    (u : ∀ x y i, OnCore B x i → Rel G x y →
      ∃ k, ∀ n, k ≤ n → Forecast P y i n (priorWord r d x n) (block r d x n)) :
    ∃ I R W, Recovery G B P m r d I R W := by
  obtain ⟨I,R,W,t⟩ := build_tables G B P r d
  refine ⟨I,R,W,t,?_,t.inverse_at g hd p u,t.fibre g hd p u,?_⟩
  · intro x y i l h
    obtain ⟨z,j,v,e⟩ := b.1 _ l
    obtain ⟨rfl,rfl⟩ := mark_inj e
    let a := encode P r d x y i
    have q : Attained G B P r d y a := ⟨x,i,l,h,rfl⟩
    refine ⟨v,cutoff P r d x y i,a,least_cutoff (u _ _ _ l h),rfl,?_,?_,t.words_at p u l h⟩
    · rw [t.1.lookup l,indexValue,obs_eq g h]
    rw [t.2.1.lookup q,inverseValue]
    unfold a
    rw [recovered hd p (u _ _ _ l h),encode,lo_cp]
  intro x z y i j l a h f e
  rw [t.1.lookup l,t.1.lookup a,indexValue,indexValue,obs_eq g h,obs_eq g f] at e
  exact injective_index hd p (u _ _ _ l h) (u _ _ _ a f) (N.ext e)

/-- With one internally Borel graph of predictions, the entire eventual
domain, all three graphs and the Borel index are constructed together. -/
theorem borel_revealed_tail (hd : 0 < d) (g : Borel G C) (p : BorelPredictor P m r d) :
    ∃ B I R W, Core B m ∧
      (∀ x y i, Rel G x y →
        (OnCore B x i ↔ i < m ∧ ∃ k, ∀ n, k ≤ n →
          Forecast P y i n (priorWord r d x n) (block r d x n))) ∧
      Recovery G B P m r d I R W ∧ BorelIndex M I := by
  obtain ⟨B,b,v⟩ := eventual_core g p
  have u : ExactOn G B P r d := fun x y i l h => ((v x y i h).mp l).2
  obtain ⟨I,R,W,t⟩ := revealed_tail hd g b p.1 u
  exact ⟨B,I,R,W,b,v,t,index_borel g p b u t.1⟩

end IURevealed
