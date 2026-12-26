import IU632MatchedStep

/-! Against either strategy, wait for matching intervals in the model.
The history records both actual moves in their original order. -/
open IU823FO IU823FO.TraceP
noncomputable section
namespace InvariantsUniversality.Chapter6.InternalJ
universe u
variable {M : Model.{u}} {s : Fn M}
set_option maxHeartbeats 1000000
set_option maxRecDepth 3000

namespace MatchGame

/-- The pair of a strategy key and a free word determines the two moves
via a and b. The accumulating word u can start with any fixed opening v. -/
theorem simulate {a b : Fn M} (hs : Inside s) (ha : Inside a) (hb : Inside b)
    (v : N M) {x : Real M} (hx : Matched (Sparse.pool s) x) :
    ∃ p q t u : Fn M, Inside p ∧ Inside q ∧ Inside u ∧ u 0 = v ∧
      (∀ i, p i = a (cp (cp i (history p q i)) (t i))) ∧
      (∀ i, q i = b (cp (cp i (history p q i)) (t i))) ∧
      (∀ i, u (S i) = put (put (u i) (t i)) (lo (s (cp (cp i (history p q i)) (t i))))) ∧
      ∀ i j, lo v ≤ j → j < lo (u i) → bit x j = IU823FO.bool (look (u i) j) := by
  let g := fun i w : N M =>
    let k := cp i (lo w)
    let t := offer s x k (lo (hi w))
    let c := cp k t
    cp (cp (lo w) (cp (a c) (b c))) (put (put (hi w) t) (lo (s c)))
  have hg : Step g := by
    intro Γ A i w hi hw
    have ht := num_offer hs x (hi.cp hw.lo) hw.hi.lo
    have hc := (hi.cp hw.lo).cp ht
    exact (hw.lo.cp (((FnV.fixed ha).call hc).cp ((FnV.fixed hb).call hc))).cp
      ((hw.hi.put ht).put ((FnV.fixed hs).call hc).lo)
  let w := iter (cp 0 v) g
  have hw : Inside w := graph_exists (Num.iter (s:=fun _ => g)
    (Num.const _) (Num.norm (V.root M)) (hg (Num.norm (V.last _).up) (Num.norm (V.last _))))
  let h := fun i => lo (w i)
  let u := fun i => hi (w i)
  let t := fun i => offer s x (cp i (h i)) (lo (u i))
  let c := fun i => cp (cp i (h i)) (t i)
  let p := fun i => a (c i)
  let q := fun i => b (c i)
  have hh : Inside h := (Computes.self hw).left.1
  have hu : Inside u := (Computes.self hw).right.1
  have dv := Num.norm (V.root M)
  have dh := (FnV.fixed hh).call dv
  have du := (FnV.fixed hu).call dv
  have dc := (dv.cp dh).cp (num_offer hs x (dv.cp dh) du.lo)
  have hp : Inside p := graph_exists ((FnV.fixed ha).call dc)
  have hq : Inside q := graph_exists ((FnV.fixed hb).call dc)
  have zero : w 0 = cp 0 v := iter_zero _ hg
  have step (i) : w (S i) = cp (cp (h i) (cp (p i) (q i)))
      (put (put (u i) (t i)) (lo (s (c i)))) := iter_succ _ hg _
  have hist (i) : history p q i = h i := by
    apply hist_calc hp hq hh
    · unfold h; rw [zero, lo_cp]
    · intro j
      rw [show h (S j) = lo (w (S j)) from rfl, step, lo_cp]
  have init : u 0 = v := by unfold u; rw [zero, hi_cp]
  have next (i) : u (S i) = put (put (u i) (t i)) (lo (s (c i))) := by
    rw [show u (S i) = hi (w (S i)) from rfl, step, hi_cp]
  refine ⟨p, q, t, u, hp, hq, hu, init, ?_, ?_, ?_, ?_⟩
  · intro i; rw [hist]
  · intro i; rw [hist]
  · intro i; rw [hist]; exact next i
  intro i
  apply D.ind (r:=fun n => ∀ j, lo v ≤ j → j < lo (u n) →
    bit x j = IU823FO.bool (look (u n) j)) _ _ _ i
  · rw [← hu.graph.fun_eq, ← (bitIn x).graph.fun_eq]
    fw
  · rw [init]
    exact fun _ l h => (nlt l h).elim
  intro n ih j l high
  rw [next] at high ⊢
  rcases split_lt j (lo (u n)) with e|e
  · have ext := (prePut (u n) (t n)).trans (prePut _ (lo (s (c n))))
    rw [← ext.2 j e]
    exact ih _ l e
  · exact fresh hs hx (u n) (cp n (h n)) j e high

end MatchGame

theorem matched_second (hs : Inside s) {x : Real M} (hx : Matched (Sparse.pool s) x) :
    ∃ p q : Fn M, Inside p ∧ Inside q ∧
      (∀ n, q n = s (cp (cp n (history p q n)) (p n))) ∧ input p q = x := by
  have hh : Inside (M:=M) hi := graph_exists (by fd)
  obtain ⟨p, q, t, u, hp, hq, hu, init, a, b, step, matchx⟩ :=
    MatchGame.simulate hs hh hs 0 hx
  have pt (i) : p i = t i := (a i).trans (hi_cp _ _)
  have ew (i) : word p q i = u i := by
    apply word_calc hp hq hu init
    intro j
    rw [step, pt, b]
  refine ⟨p, q, hp, hq, fun i => ?_, ?_⟩
  · rw [pt, b]
  apply Real.by_bit
  intro i
  have l := tll (next i) ((words hp hq).size (S i))
  rw [read_bit hp hq l, ew]
  rw [ew] at l
  exact (matchx _ _ (lo_zero.symm ▸ zle _) l).symm

/-- After the opening move of I, a free word t is played as II's move
cp(t,0). The low coordinate of the simulated response is I's next move. -/
theorem matched_first (hs : Inside s) :
    ∃ w : Fn M, Chain w ∧ ∀ x, Matched w x →
      ∃ p q : Fn M, Inside p ∧ Inside q ∧
        (∀ n, p n = s (cp n (history p q n))) ∧ E0 (input p q) x := by
  let a := fun c => s (lo c)
  let b := fun c : N M => cp (hi c) 0
  let f := fun c => cp (s (cp (S (lo (lo c))) (cp (hi (lo c)) (cp (a c) (b c))))) 0
  have ha : Inside a := graph_exists ((FnV.fixed hs).call (Num.norm (V.root M)).lo)
  have hb : Inside b := graph_exists (by unfold b; fd)
  have hf : Inside f := by
    unfold f a b
    rw [← hs.graph.fun_eq]
    apply graph_exists
    fd
  let v := put 0 (s (cp 0 0))
  refine ⟨Sparse.pool f, Sparse.pool_chain hf, fun x hx => ?_⟩
  obtain ⟨p, q, t, u, hp, hq, hu, init, pa, qb, step, matchx⟩ :=
    MatchGame.simulate hf ha hb v hx
  have ep (i) : p i = s (cp i (history p q i)) := by
    rw [pa]
    simp only [a, lo_cp]
  have eq (i) : q i = cp (t i) 0 := by
    rw [qb]
    simp only [b, hi_cp]
  have shift (i) : u (S i) = put (put (u i) (lo (q i))) (p (S i)) := by
    rw [step, ep (S i), hist_s hp hq, ep i, eq i]
    simp only [f, a, b, lo_cp, hi_cp]
  have ew (i) : u i = put (word p q i) (p i) := by
    apply D.ind (r:=fun n => u n = put (word p q n) (p n)) _ _ _ i
    · rw [← hu.graph.fun_eq, ← hp.graph.fun_eq, ← hq.graph.fun_eq]
      fpure
    · rw [init, word_zero hp hq, ep, hist_zero hp hq]
    · intro j ih
      rw [shift, ih, word_s hp hq]
  refine ⟨p, q, hp, hq, ep, lo v, ?_⟩
  intro i hi
  have l := tll (next i) ((words hp hq).size (S i))
  have pre : Pre (word p q (S i)) (u (S i)) := by rw [ew]; exact prePut _ _
  rw [read_bit hp hq l, pre.2 i l]
  exact (matchx _ _ hi (tll l pre.1)).symm

end InvariantsUniversality.Chapter6.InternalJ
