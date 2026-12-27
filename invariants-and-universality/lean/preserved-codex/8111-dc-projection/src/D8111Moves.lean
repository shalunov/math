import D8111Connectives

/-! A single explicit open code for failure to follow a strategy. -/
open IU16410 IU823FO IU821FO IU8111
noncomputable section
namespace IU8111DC
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 1100000
set_option maxRecDepth 4300
variable {Γ : Type u} {A : Ctx M Γ} {C : Chart M}
variable {i j k : Γ → N M} {x y : Γ → Real M} {s t : Γ → Fn M}
variable {a b e : Γ → M.obj}

def moveOK (side : Prop) (s p q : Fn M) (n : N M) :=
  if side then p n = s (cp n (history p q n))
    else q n = s (cp (cp n (history p q n)) (p n))

def mismatch (side : Prop) (s : Fn M) (k : N M) :=
  if moveOK side s (look (lo (hi k))) (look (hi (hi k))) (lo k) then 0
  else S (cp (S (lo k)) (hi k))

def violations (side : Prop) (s : Fn M) (w : N M) :=
  if lo w = 0 then unionTag M else leafTag (mismatch side s (first w))

theorem violations_in (side : Prop) {s : Fn M} (h : Inside s) : Inside (violations side s) := by
  let n := Num.norm (V.root M)
  let k := firstD n
  let p := lookupD k.hi.lo
  let q := lookupD k.hi.hi
  let y := k.lo.cp (Num.history p q k.lo)
  have d : D (base M) (fun z => moveOK side s
      (look (lo (hi (first (asN M z))))) (look (hi (hi (first (asN M z)))))
      (lo (first (asN M z)))) := by
    by_cases e : side
    · simp only [moveOK,ite_eq_left e]
      exact (p.call k.lo).eq ((FnV.fixed h).call y)
    simp only [moveOK,ite_eq_right e]
    exact (q.call k.lo).eq ((FnV.fixed h).call (y.cp (p.call k.lo)))
  have m : Num (base M) (fun z => mismatch side s (first (asN M z))) :=
    Num.cond d (Num.const 0) (k.lo.s.cp k.hi).s
  exact graph_exists (Num.cond (n.lo.eq (Num.const 0)) (Num.const (unionTag M))
    ((Num.const (S (1:N M))).cp m))

theorem play_front (p : Plays M) (n : N M) :
    (playBasis M).front (addr p) n = cp (tab n p.1.val) (tab n p.2.val) := by
  change pairPrefix M (M.ordered (graphOf p.1.val) (graphOf p.2.val)) n = _
  simp only [pairPrefix,fst_pair,snd_pair,p.1.2.graph.fun_eq,p.2.2.graph.fun_eq]

theorem move_on_prefix (side : Prop) (s : Fn M) (p : Plays M) (n : N M) :
    moveOK side s (look (tab (S n) p.1.val)) (look (tab (S n) p.2.val)) n ↔
    moveOK side s p.1.val p.2.val n := by
  have e := (history_exact (lookup_in (tab (S n) p.1.val)) (lookup_in (tab (S n) p.2.val))
    p.1.2 p.2.2 n).mpr (fun i t => ⟨look_tab p.1.2 (trans t (next n)),look_tab p.2.2 (trans t (next n))⟩)
  rw [moveOK,moveOK,e,look_tab p.1.2 (next n),look_tab p.2.2 (next n)]

theorem failed_iff (side : Prop) (s : Fn M) (p : Plays M) :
    (∃ i, CylTest (playBasis M) (addr p) (mismatch side s i)) ↔ ¬ follows side s p := by
  constructor
  · rintro ⟨i,h⟩ g
    unfold mismatch at h
    split at h
    · exact h.1 rfl
    next d =>
      have v := h.2
      rw [pred_s,lo_cp,hi_cp,play_front] at v
      rw [← v,lo_cp,hi_cp] at d
      exact d ((move_on_prefix side s p _).mpr (g _))
  intro h
  obtain ⟨n,v⟩ := Classical.not_forall.mp h
  have t : ¬moveOK side s (look (tab (S n) p.1.val)) (look (tab (S n) p.2.val)) n :=
    fun a => v ((move_on_prefix side s p n).mp a)
  refine ⟨cp n (cp (tab (S n) p.1.val) (tab (S n) p.2.val)),?_⟩
  simp only [mismatch,lo_cp,hi_cp,ite_eq_right t,CylTest,pred_s,play_front,ne_eq,sn,
    not_false_eq_true,true_and]

theorem violation_reads (side : Prop) (s : Fn M) {r : Real M}
    (a : ∀ w, tag r w = violations side s w) :
    IU8111DC.Reads r (fun p => ¬follows side s p) := by
  have l (w) (d : lo w ≠ 0) (i) : ¬active (tag r w) i := by
    rw [a,violations,ite_eq_right d,active,leafTag,lo_cp]
    rintro (e|⟨e,_⟩)
    · exact sn _ e
    exact sn _ (injS e)
  have h : Well r := by
    intro X step w
    exact step w (fun i _ => step _ (fun j t => (l (child w i)
      (by rw [len_child]; exact sn _) j t).elim))
  refine ⟨h,fun p => ?_⟩
  dsimp only
  rw [← failed_iff side s p,eval,recurse _ _ _ h,a,violations,len_nil,ite_eq_left rfl,gate_union]
  apply exists_congr
  intro i
  rw [recurse _ _ _ h,a,violations,ite_eq_right (show lo (child (nilW M) i) ≠ 0 by
    rw [len_child]; exact sn _),first_child_zero _ _ len_nil,gate_leaf]

end IU8111DC
