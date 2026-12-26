import IU851Payoff
open IU16410 IU823FO
noncomputable section
namespace IU851
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 1300000
set_option maxRecDepth 3500

theorem iterate_inside (z : N M) {f : N M → N M → N M} (hf : Step f) :
    Inside (iter z f) := by
  apply graph_exists
  exact Num.iter (s:=fun _ => f) (Num.const z) (Num.norm (V.root M))
    (hf (Num.norm (V.last _).up) (Num.norm (V.last _)))

theorem hist_eq {h : Fn M} (p q : Fn M) (hh : Inside h) (z : h 0 = 0)
    (step : ∀ n, h (S n) = cp (h n) (cp (p n) (q n))) (i : N M) :
    history p q i = h i := by
  obtain ⟨g,hg⟩ := hh
  have t : Trace 0 (fun n v => cp v (cp (p n) (q n))) i g := by
    rw [Trace,hg.fun_eq]
    exact ⟨z,fun n _ => step n⟩
  exact t.unique.trans (hg.val_eq i)

theorem left_inside {u : Fn M} (h : Inside u) : Inside (fun i => lo (u i)) :=
  graph_exists ((FnV.fixed h).call (Num.norm (V.root M))).lo
theorem right_inside {u : Fn M} (h : Inside u) : Inside (fun i => hi (u i)) :=
  graph_exists ((FnV.fixed h).call (Num.norm (V.root M))).hi
theorem succ_inside {u : Fn M} (h : Inside u) : Inside (fun i => u (S i)) :=
  graph_exists ((FnV.fixed h).call (Num.norm (V.root M)).s)

/-- Run two copies of the first player's strategy. The first opponent
copies the other board, the second opponent copies one round ahead. -/
theorem first_twins {u : Fn M} (hu : Inside u) :
    ∃ p r : Fn M, Inside p ∧ Inside r ∧
    (∀ i, p i = u (cp i (history p r i))) ∧
    (∀ i, r i = u (cp i (history r (fun j => p (S j)) i))) := by
  let a (n t : N M) := u (cp n (lo t))
  let b (n t : N M) := u (cp n (hi t))
  let l (n t : N M) := cp (lo t) (cp (a n t) (b n t))
  let f (n t : N M) := cp (l n t) (cp (hi t) (cp (b n t) (u (cp (S n) (l n t)))))
  have ha : Step a := fun i t => (FnV.fixed hu).call (i.cp t.lo)
  have hb : Step b := fun i t => (FnV.fixed hu).call (i.cp t.hi)
  have hl : Step l := fun i t => t.lo.cp ((ha i t).cp (hb i t))
  have hf : Step f := fun i t =>
    (hl i t).cp (t.hi.cp ((hb i t).cp ((FnV.fixed hu).call (i.s.cp (hl i t)))))
  let z := iter (cp 0 0) f
  have hz : Inside z := iterate_inside _ hf
  have e : z 0 = cp 0 0 := iter_zero _ hf
  have s (i : N M) : z (S i) = f i (z i) := iter_succ _ hf i
  let p : Fn M := fun i => a i (z i)
  let r : Fn M := fun i => b i (z i)
  have hp : Inside p := graph_exists (ha (Num.norm (V.root M))
    ((FnV.fixed hz).call (Num.norm (V.root M))))
  have hr : Inside r := graph_exists (hb (Num.norm (V.root M))
    ((FnV.fixed hz).call (Num.norm (V.root M))))
  refine ⟨p,r,hp,hr,?_,?_⟩
  · have eq := hist_eq p r (left_inside hz) (by rw [e,lo_cp]) (by
      intro i
      rw [s]; exact lo_cp _ _)
    intro i; rw [eq]
  · have eq := hist_eq r (fun j => p (S j)) (right_inside hz) (by rw [e,hi_cp]) (by
      intro i
      change hi (z (S i)) = cp (hi (z i)) (cp (r i) (u (cp (S i) (lo (z (S i))))))
      rw [s]; unfold f; rw [hi_cp,lo_cp])
    intro i; rw [eq]

/-- Against two copies of II, carry the next first move in the state.
Both opposing moves dominate the previous reply on the other board. -/
theorem second_twins {u : Fn M} (hu : Inside u) :
    ∃ p q r t : Fn M, Inside p ∧ Inside q ∧ Inside r ∧ Inside t ∧
    (∀ i, q i = u (cp (cp i (history p q i)) (p i))) ∧
    (∀ i, t i = u (cp (cp i (history r t i)) (r i))) ∧
    (∀ i, q i ≤ r i) ∧ (∀ i, t i ≤ p (S i)) ∧ (∀ i, i ≤ r i) := by
  let a (_n z : N M) := hi z
  let b (n z : N M) := u (cp (cp n (lo (lo z))) (a n z))
  let c (n z : N M) := plus (b n z) n
  let d (n z : N M) := u (cp (cp n (hi (lo z))) (c n z))
  let f (n z : N M) := cp (cp (cp (lo (lo z)) (cp (a n z) (b n z)))
    (cp (hi (lo z)) (cp (c n z) (d n z)))) (d n z)
  have ha : Step a := fun _ z => z.hi
  have hb : Step b := fun n z => (FnV.fixed hu).call ((n.cp z.lo.lo).cp z.hi)
  have hc : Step c := fun n z => (hb n z).add n
  have hd : Step d := fun n z => (FnV.fixed hu).call ((n.cp z.lo.hi).cp (hc n z))
  have hf : Step f := fun n z =>
    ((z.lo.lo.cp ((ha n z).cp (hb n z))).cp
      (z.lo.hi.cp ((hc n z).cp (hd n z)))).cp (hd n z)
  let z := iter (cp (cp 0 0) 0) f
  have hz : Inside z := iterate_inside _ hf
  have e : z 0 = cp (cp 0 0) 0 := iter_zero _ hf
  have s (i : N M) : z (S i) = f i (z i) := iter_succ _ hf i
  let p : Fn M := fun i => a i (z i)
  let q : Fn M := fun i => b i (z i)
  let r : Fn M := fun i => c i (z i)
  let t : Fn M := fun i => d i (z i)
  have int (w : N M → N M → N M) (hw : Step w) : Inside (fun i => w i (z i)) :=
    graph_exists (hw (Num.norm (V.root M)) ((FnV.fixed hz).call (Num.norm (V.root M))))
  refine ⟨p,q,r,t,int _ ha,int _ hb,int _ hc,int _ hd,?_,?_,fun _ => leP _ _,?_,fun _ => leQ _ _⟩
  · have eq := hist_eq p q (left_inside (left_inside hz)) (by rw [e,lo_cp,lo_cp]) (by
      intro i; rw [s]; unfold f; rw [lo_cp,lo_cp])
    intro i; rw [eq]
  · have eq := hist_eq r t (right_inside (left_inside hz)) (by rw [e,lo_cp,hi_cp]) (by
      intro i; rw [s]; unfold f; rw [lo_cp,hi_cp])
    intro i; rw [eq]
  · intro i
    change d i (z i) ≤ hi (z (S i))
    rw [s]; unfold f; rw [hi_cp]; exact IU823FO.refl _

end IU851
