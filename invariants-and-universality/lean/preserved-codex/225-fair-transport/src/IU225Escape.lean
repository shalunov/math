import IU225Select
open IU16410 IU823FO Classical
noncomputable section
namespace IU225.Avoid
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 5000000
set_option maxRecDepth 5000

open Watch
variable {x : M.obj} {j b : N M} {w v : Watch M}
theorem earn (g : M.obj) (enabled : Has w.active j)
    (hit : ∀ i, w.used j i → w.wins j x i)
    (inc : ∀ i, val M g i < val M g (S i))
    (sites : ∀ i, i < w.len j → w.used j (val M g i))
    (bound : w.len j ≤ b) :
    powTwo b ≤ w.stake x (val M g (w.len j)) b j := by
  have low (n : N M) : n ≤ w.len j →
      powTwo (plus (cut b (w.len j)) n) ≤ w.stake x (val M g n) b j := by
    apply D.ind (r:=fun n => n ≤ w.len j →
      powTwo (plus (cut b (w.len j)) n) ≤ w.stake x (val M g n) b j) _ _ _ n
    · unfold len powTwo; funds
    · intro _
      have t := w.wins_mono hit b (zle (val M g 0))
      rw [stakeZ,start,ite_eq_left enabled] at t
      rwa [p0]
    · intro i ih u
      have a := sites i (Sle.mp u)
      have k := tmon (ih (.inr (Sle.mp u)))
      apply ll _ (w.wins_mono hit b (Sle.mpr (inc i)))
      rw [stakeS,change,ite_eq_left a,ite_eq_left (hit _ a),ps,powerS]
      exact k
  have t := low _ (refl _)
  rwa [show plus (cut b (w.len j)) (w.len j) = b from IU863.rem_spec bound] at t

theorem against (b : N M) (h : two M ≤ b) : powTwo (cut b 1) < powTwo b := by
  have e : twice (powTwo (cut b 1)) = powTwo b :=
    (pay (a:=0) (b:=b) (llt (zle 1) (Sle.mp h))).trans (congrArg powTwo (cut0 b))
  exact (show powTwo (cut b 1) < twice (powTwo (cut b 1)) from strictHalf _)
    |> fun k => tll k (.inl e)

theorem cannot_hit (h : ∀ n, Safe w v x n) (g : M.obj) (live : Has w.active j)
    (inc : ∀ i, val M g i < val M g (S i))
    (sites : ∀ i, i < w.len j → w.used j (val M g i)) :
    ¬ ∀ i, w.used j i → w.wins j x i := by
  intro u
  obtain ⟨m,b,a,l,t⟩ := h (val M g (w.len j)) j
  exact nlt (ll (earn g live u inc sites (l.2 _ a).1)
    (ll (w.stake_le _ _ _ a) (ll (leP _ _) t))) (against b l.1)

theorem Safe.symm (n : N M) (h : Safe w v x n) : Safe v w x n := by
  intro j
  obtain ⟨m,b,e,⟨d,k⟩,a⟩ := h j
  exact ⟨m,b,e,⟨d,fun i hi => (k i hi).symm⟩,by rw [comm]; exact a⟩

theorem begin_safe (u : Budget w.active w.lens (two M)) (on : v.active = M.omega)
    (len : ∀ j, v.len j = length j) (x : M.obj) : Safe w v x 0 := by
  intro j
  obtain ⟨b,g,l,t,k⟩ := raiseBudget u (S j) (S (S (S j)))
  refine ⟨S j,b,IU823FO.next j,⟨g,fun i hi => ⟨t i hi,?_⟩⟩,?_⟩
  · rw [len]; exact ll (reserve _ _ hi) l
  rw [book_start,book_start,on]
  exact ll (monot k (geometric (l:=v.lens) len l)) (.inl (pay (Sle.mp g)))

/-- Every conull tape event meets the complement of an arbitrary
internally enumerated family on a prescribed, possibly sparse row. -/
theorem escape {P : Real M → Prop} (h : Full P) (y : N M)
    (f : Fn M) (coded : Inside f) :
    ∃ r, P r ∧ ∀ j : N M, ¬ ∀ i : N M, bit (row r y) i = f (cp j i) := by
  obtain ⟨F,rfl⟩ := coded.repr
  obtain ⟨a,l,u,costs,cover⟩ := h (two M)
  obtain ⟨g,hg⟩ := code (M:=M) (f:=fun i => i) (by fd)
  obtain ⟨t,ht⟩ := code (M:=M) (f:=cp y) (by fd)
  obtain ⟨s,hs⟩ := code (M:=M) (f:=length) (by unfold length; fd)
  let I := fun z => hi z < val M l (lo z)
  let J := fun z => cp y (hi (hi z)) = hi z ∧ hi (hi z) < length (lo z)
  let E := fun z => val M F (cp (lo z) (hi (hi z))) ≠ 0
  let w : Watch M := ⟨a,l,collect M I,u⟩
  let v : Watch M := ⟨M.omega,s,collect M J,collect M E⟩
  have sp (j i) : w.used j i ↔ i < val M l j := by
    have e := collect_spec (P:=I) (M:=M) (by unfold I; fd) (cp j i)
    simp only [I,lo_cp,hi_cp] at e; exact e
  have sv (j i) : v.used j i ↔ cp y (hi i) = i ∧ hi i < length j := by
    have e := collect_spec (P:=J) (M:=M) (by unfold J length; fd) (cp j i)
    simp only [J,lo_cp,hi_cp] at e; exact e
  have sb (j i) : Has v.bits (cp j i) ↔ val M F (cp j (hi i)) ≠ 0 := by
    have e := collect_spec (P:=E) (M:=M) (by unfold E; fd) (cp j i)
    simp only [E,lo_cp,hi_cp] at e; exact e
  have vl (j) : v.len j = length j := congrFun hs _
  obtain ⟨r,k⟩ := chooseSafe w v (begin_safe costs rfl vl)
  refine ⟨r,?_,?_⟩
  · apply Classical.byContradiction; intro bad
    obtain ⟨j,hj,e⟩ := cover r bad
    apply cannot_hit k g (j:=j) hj (by rw [hg]; exact IU823FO.next)
      (fun i h => (sp _ _).mpr (by rw [hg]; exact h))
    exact fun i hi => e _ ((sp _ _).mp hi)
  · intro j e
    apply cannot_hit (fun n => Safe.symm n (k n)) t (j:=j) j.ok
      (by rw [ht]; exact fun i => cp_lt (strictR _ (IU823FO.next _)))
      (by intro i hi; apply (sv j _).mpr; rw [ht,hi_cp]; rw [vl] at hi; exact ⟨rfl,hi⟩)
    intro i hi
    have a := ((sv _ _).mp hi).1
    unfold wins
    rw [sb,← e]
    change M.mem i.v r.v ↔ _
    have b := row_spec r y (IU823FO.hi i)
    rw [a] at b
    rw [← b]
    unfold bit
    split
    next p => exact iff_of_true p nz
    next p => exact iff_of_false p (fun h => h rfl)
end IU225.Avoid
