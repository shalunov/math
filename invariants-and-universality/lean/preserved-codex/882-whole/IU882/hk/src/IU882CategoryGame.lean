import IU882CategoryTask
open IU823FO IU16410 IU882 Classical
noncomputable section
namespace IU882.Baire
open Ray
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 1800000
set_option maxRecDepth 3500
variable {Γ : Type u} {A : Ctx M Γ} {a b c d : Γ → N M}
variable {p q f : Fn M} {x y z : Real M} {r t : Γ → Real M}


theorem eq_by_step {T : N M → N M → N M} (a : Inside p) (b : Inside q)
    (c : p 0 = q 0) (d : ∀ i, p (S i) = T i (p i)) (e : ∀ i, q (S i) = T i (q i)) : p = q := by
  funext i
  apply D.ind (r:=fun n => p n = q n) _ c _ i
  · obtain ⟨_,rfl⟩ := a.repr; obtain ⟨_,rfl⟩ := b.repr; fd
  · intro j h; rw [d,e,h]

theorem trace_tail (h : Chain f) (a : Inside p) (b : Inside q)
    (k : ∀ n i, i < lo (f n) → path p q i = look (f n) i)
    (u : ∀ n i, lo (f n) ≤ i → i < lo (f (S n)) → bit x i = label (f (S n)) i) :
    E0 x (display p q) := by
  refine ⟨lo (f 0),fun i e => ?_⟩
  apply D.ind (r:=fun n => i < lo (f n) → bit x i = bit (display p q) i) _
    (fun t => (nlt e t).elim) _ (S i) (tll (next i) (h.size _))
  · obtain ⟨_,l⟩ := h.internal.repr; rw [l]; fd
  · intro n ih t
    rcases split_lt i (lo (f n)) with l|l
    · exact ih l
    · rw [display_bit a b,k _ _ t]; exact u n i l t

theorem realize_generic {first : Prop} (h : Inside f) (e : genericFor first f x) :
    ∃ p q : Fn M, Inside p ∧ Inside q ∧ Follows first f p q ∧ E0 x (display p q) := by
  let P := fits first f x
  have d : Searchable P := fun i j l => dFits _ h (RV.const _) i j l
  let init := cp (start first f) (firstWord first f)
  let T := fun n z => playStep first f n z (seek P n z)
  have t : Step T := fun i j => dPlay _ h i j (seekStep d i j)
  let Z := iter init T
  let U := fun i => lo (Z i)
  let W := fun i => hi (Z i)
  let O := fun i => seek P i (Z i)
  let s := other M first
  have c := Computes.self (insideIter t init)
  have z₀ : Z 0 = init := iter_zero _ t
  have k (n) : Z (S n) = playStep first f n (Z n) (O n) := iter_succ _ t n
  have u (n) : U (S n) = update first f n (U n) (O n) := by
    unfold U; rw [k,playStep,lo_cp]
  have v (n) : W (S n) = paint (paint (W n) s (O n)) (opp s) (hi (U (S n))) := by
    rw [u]; unfold W; rw [k,playStep,hi_cp]
  have o : Inside O := by
    obtain ⟨_,l⟩ := (show Inside Z from c.1).repr
    unfold O; rw [l]; apply graph_exists; apply seekStep d <;> fd
  have g : U 0 = start first f := by unfold U; rw [z₀]; unfold init; rw [lo_cp]
  obtain ⟨p,q,a,b,r,w,m,z,y,l⟩ := replay c.left.1 o g u
  have w₀ : W 0 = firstWord first f := by unfold W; rw [z₀]; unfold init; rw [hi_cp]
  have eq : w = W := eq_by_step (T:=fun i j => paint (paint j s (O i)) (opp s) (hi (U (S i))))
    m.internal c.right.1 (z.trans w₀.symm) y v
  rw [eq] at m l
  refine ⟨_,_,a,b,r,trace_tail m a b l (fun n => ?_)⟩
  unfold W
  rw [k]
  exact seek_spec d (e n (Z n))
end IU882.Baire
