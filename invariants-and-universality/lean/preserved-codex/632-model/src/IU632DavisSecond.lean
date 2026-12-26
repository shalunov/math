import IU632DavisGame

/-! A winning strategy for II assigns each real in the target a natural
code at which every offer fails to continue that real. -/
open IU16410 IU823FO IU823FO.TraceP
noncomputable section
namespace InvariantsUniversality.Chapter6.InternalJ.Davis
open Classical
universe u
variable {M : Model.{u}} {s : Fn M} {x y : Real M}
variable {Γ : Type u} {A : Ctx M Γ} {v n k m a c : Γ → N M} {r : Γ → Real M}
set_option maxHeartbeats 1000000
set_option maxRecDepth 3000

def Stem (x : Real M) (v n : N M) :=
  ∀ j, j < n → bit x j = IU823FO.bool (look v j)
def Good (s : Fn M) (x : Real M) (k m a : N M) :=
  m ≤ lo a ∧ Stem x (hi a) (lo a) ∧ bit x (lo a) = IU823FO.bool (s (cp k a))
def Block (s : Fn M) (x : Real M) (c : N M) :=
  Stem x (hi (hi c)) (lo (hi c)) ∧ ¬ ∃ a, Good s x (lo c) (lo (hi c)) a
def offer (s : Fn M) (x : Real M) (k m : N M) :=
  pick 0 (Least (Good s x k m))

theorem stem_tab (x : Real M) (n : N M) : Stem x (tab n (bit x)) n := by
  intro j hj
  rw [look_tab (bitIn x) hj, bit_bool]

theorem d_stem (hr : RV A r) (hv : Num A v) (hn : Num A n) :
    D A (fun t => Stem (r t) (v t) (n t)) := by
  unfold Stem
  apply D.allN
  have j := Num.norm (V.last A)
  exact (j.lt hn.up).imp ((hr.up.bit.call j).eq (hv.up.look j).bool)

theorem d_good (hs : Inside s) (hr : RV A r) (hk : Num A k) (hm : Num A m) (ha : Num A a) :
    D A (fun t => Good s (r t) (k t) (m t) (a t)) :=
  (hm.le ha.lo).and ((d_stem hr ha.hi ha.lo).and
    ((hr.bit.call ha.lo).eq ((FnV.fixed hs).call (hk.cp ha)).bool))

theorem d_block (hs : Inside s) (hr : RV A r) (hc : Num A c) :
    D A (fun t => Block s (r t) (c t)) := by
  unfold Block
  exact (d_stem hr hc.hi.hi hc.hi.lo).and (D.exN
    (r:=fun t a => Good s (r t) (lo (c t)) (lo (hi (c t))) a)
    (d_good hs hr.up hc.lo.up hc.hi.lo.up (Num.norm (V.last A)))).neg

theorem num_offer (hs : Inside s) (x : Real M) (hk : Num A k) (hm : Num A m) :
    Num A (fun t => offer s x (k t) (m t)) := by
  unfold offer
  apply Num.pick
  unfold Least
  repeat' first | with_reducible apply d_good hs | fo6

/-- A common blocking code would let I offer the two possible values at
the first disagreement. Either answer would continue one of the reals. -/
theorem unique {c : N M} (u : Block s x c) (v : Block s y c) : x = y := by
  apply Classical.byContradiction
  intro ne
  have diff : ∃ i, bit x i ≠ bit y i := Classical.byContradiction fun h =>
    ne (Real.by_bit fun i => Classical.byContradiction fun he => h ⟨i, he⟩)
  obtain ⟨i, nebit, less⟩ := least_exists (p:=fun j => bit x j ≠ bit y j) (by
    rw [← (bitIn x).graph.fun_eq, ← (bitIn y).graph.fun_eq]
    fd) diff
  have late : lo (hi c) ≤ i := (total _ _).resolve_right fun e =>
    nebit ((u.1 i e).trans (v.1 i e).symm)
  let a := cp i (tab i (bit x))
  have common : Stem y (tab i (bit x)) i := by
    intro j hj
    rw [(not_not.mp (less j hj)).symm]
    exact stem_tab x i j hj
  have covers (w : N M) : bit x i = IU823FO.bool w ∨ bit y i = IU823FO.bool w := by
    rcases bit_cases x i with hx|hx <;> rcases bit_cases y i with hy|hy <;>
      by_cases t : w = 0 <;> simp [IU823FO.bool, t, hx, hy] at nebit ⊢
  rcases covers (s (cp (lo c) a)) with e|e
  · apply u.2
    refine ⟨a, ?_⟩
    unfold Good
    rw [show lo a = i from lo_cp _ _, show hi a = tab i (bit x) from hi_cp _ _]
    exact ⟨late, stem_tab x i, e⟩
  · apply v.2
    refine ⟨a, ?_⟩
    unfold Good
    rw [show lo a = i from lo_cp _ _, show hi a = tab i (bit x) from hi_cp _ _]
    exact ⟨late, common, e⟩

theorem extend_agree {w k a : N M} (h : Stem x w (lo w)) (g : Good s x k (lo w) a) :
    Stem x (extend w a (s (cp k a))) (lo (extend w a (s (cp k a)))) := by
  intro i hi
  rw [read_extend hi]
  have e : atBit w a = lo a := ite_eq_right (nlt g.1)
  rw [size_extend, e] at hi
  rw [e]
  split
  · exact h i (by assumption)
  split
  · exact g.2.1 i (by assumption)
  next late =>
    have eq : i = lo a := (ltS.mp hi).resolve_right late
    rw [eq]
    exact g.2.2

/-- In the absence of a blocking code, iterate least compatible offers
against s. The coding state consists of the history and current word. -/
theorem unblocked (hs : Inside s) (hx : ¬ ∃ c, Block s x c) :
    ∃ p q : Fn M, Inside p ∧ Inside q ∧
      (∀ i, q i = s (cp (cp i (history p q i)) (p i))) ∧ result p q = x := by
  have all (k m) : ∃ a, Good s x k m a := by
    apply Classical.byContradiction
    intro e
    apply hx
    refine ⟨cp k (cp m (tab m (bit x))), ?_⟩
    simp only [Block, lo_cp, hi_cp]
    exact ⟨stem_tab x m, e⟩
  have spec (k m) : Good s x k m (offer s x k m) := by
    obtain ⟨a,ha⟩ := least_exists (p:=Good s x k m)
      (d_good hs (.const x) (Num.const _) (Num.const _) (Num.norm (V.root M))) (all k m)
    have e : offer s x k m = a :=
      pick_spec ha (fun _ h => anti (Least.le h ha.1) (ha.le h.1))
    rw [e]
    exact ha.1
  let g := fun i w : N M =>
    let k := cp i (lo w)
    let a := offer s x k (lo (hi w))
    let b := s (cp k a)
    cp (cp (lo w) (cp a b)) (extend (hi w) a b)
  have hg : Step g := by
    intro Γ A i w di dw
    have dk := di.cp dw.lo
    have da := num_offer hs x dk dw.hi.lo
    have db := (FnV.fixed hs).call (dk.cp da)
    exact (dw.lo.cp (da.cp db)).cp (num_extend dw.hi da db)
  let w := iter (cp 0 0) g
  have hw : Inside w := graph_exists (Num.iter (s:=fun _ => g)
    (Num.const _) (Num.norm (V.root M)) (hg (Num.norm (V.last _).up) (Num.norm (V.last _))))
  let h := fun i => lo (w i)
  let u := fun i => hi (w i)
  let p := fun i => offer s x (cp i (h i)) (lo (u i))
  let q := fun i => s (cp (cp i (h i)) (p i))
  have hh : Inside h := (Computes.self hw).left.1
  have hu : Inside u := (Computes.self hw).right.1
  have dv := Num.norm (V.root M)
  have dk := dv.cp ((FnV.fixed hh).call dv)
  have da := num_offer hs x dk ((FnV.fixed hu).call dv).lo
  have hp : Inside p := graph_exists da
  have hq : Inside q := graph_exists ((FnV.fixed hs).call (dk.cp da))
  have zero : w 0 = cp 0 0 := iter_zero _ hg
  have step (i) : w (S i) = cp (cp (h i) (cp (p i) (q i)))
      (extend (u i) (p i) (q i)) := iter_succ _ hg _
  have hist (i) : history p q i = h i := by
    apply hist_calc hp hq hh
    · unfold h; rw [zero, lo_cp]
    · intro j
      rw [show h (S j) = lo (w (S j)) from rfl, step, lo_cp]
  have init : u 0 = 0 := by unfold u; rw [zero, hi_cp]
  have advance (i) : u (S i) = extend (u i) (p i) (q i) := by
    rw [show u (S i) = hi (w (S i)) from rfl, step, hi_cp]
  have agrees (i) : path p q i = u i ∧ Stem x (u i) (lo (u i)) := by
    apply D.ind (r:=fun j => path p q j = u j ∧ Stem x (u j) (lo (u j))) _ _ _ i
    · rw [← hu.graph.fun_eq, ← hp.graph.fun_eq, ← hq.graph.fun_eq]
      repeat' first | with_reducible apply d_stem | with_reducible apply num_path | fo6
    · rw [path_zero hp hq, init, lo_zero]
      exact ⟨rfl, fun _ e => (lt0 _ e).elim⟩
    rintro j ⟨e,d⟩
    rw [path_s hp hq, e, advance]
    exact ⟨rfl, extend_agree d (spec (cp j (h j)) (lo (u j)))⟩
  refine ⟨p, q, hp, hq, (fun i => by rw [hist]), ?_⟩
  apply Real.by_bit
  intro i
  have l := tll (next i) ((path_chain hp hq).size (S i))
  rw [bit_result hp hq l, (agrees _).1]
  rw [(agrees _).1] at l
  exact ((agrees _).2 i l).symm

theorem second_wins {U : M.obj} (hU : sub M.mem U (cantor M)) (hs : Inside s)
    (win : ∀ p q : Fn M, Inside p → Inside q →
      (∀ i, q i = s (cp (cp i (history p q i)) (p i))) → ¬ M.mem (result p q).v U) :
    Embeds M U M.omega := by
  let code := fun z => pick 0 (Least (Block s (view M z)))
  have d : Num (base M) code := by
    unfold code
    apply Num.pick
    unfold Least
    repeat' first | with_reducible apply d_block hs | fo6
  have spec (x : Real M) (hx : M.mem x.v U) : Block s x (code x.v) := by
    have exists_code : ∃ c, Block s x c := by
      apply Classical.byContradiction
      intro h
      obtain ⟨p,q,hp,hq,e,rfl⟩ := unblocked hs h
      exact win p q hp hq e hx
    obtain ⟨c,hc⟩ := least_exists (p:=Block s x)
      (d_block hs (.const x) (Num.norm (V.root M))) exists_code
    have e : code x.v = c := by
      unfold code
      rw [view_eq]
      exact pick_spec hc (fun _ h => anti (Least.le h hc.1) (hc.le h.1))
    rw [e]
    exact hc.1
  obtain ⟨f,hf,h⟩ := graph_exists_on U (B:=fun z => M.mem z M.omega) d.v
    (fun z _ => (code z).ok)
  refine ⟨f, hf, fun x y hx hy e => ?_⟩
  let a : Real M := ⟨x, (M.power_spec _ _).mp (hU x hx)⟩
  let b : Real M := ⟨y, (M.power_spec _ _).mp (hU y hy)⟩
  rw [read_spec hf (h x hx), read_spec hf (h y hy)] at e
  have eq : code a.v = code b.v := N.ext e
  exact congrArg Real.v (unique (eq ▸ spec a hx : Block s a (code b.v)) (spec b hy))

end InvariantsUniversality.Chapter6.InternalJ.Davis
