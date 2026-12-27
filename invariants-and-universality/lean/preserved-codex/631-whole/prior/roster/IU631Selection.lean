import IU631Baire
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

def Related (R : M.obj) (n : N M) (x : Real M) := M.mem (M.ordered n.v x.v) R

/-- I requests a chart with the first move. II must output a real code for it. -/
theorem chartGame (R : M.obj) :
    ∃ W, (∀ z, M.mem z W → ∃ p q, pairPlay (M:=M) p q z) ∧
    ∀ p q : Fn M, Inside p → Inside q →
      ((∃ z, pairPlay p q z ∧ M.mem z W) ↔ ¬ Related R (p 0) (tape q)) := by
  let B := M.power (M.power (M.power M.omega))
  let P := fun z => ∃ f g, z = M.ordered f g ∧ Graph (val M f) f ∧ Graph (val M g) g ∧
    ¬ Related R (val M f 0) (tape (val M g))
  have d : D (base M) P := by
    unfold P Related
    wordsM
  obtain ⟨W,h⟩ := sep (bound M B B) d
  refine ⟨W,fun z hz => ?_,fun p q hp hq => ⟨?_,?_⟩⟩
  · obtain ⟨f,g,e,a,b,_⟩ := ((h z).mp hz).2
    exact ⟨_,_,f,g,a,b,e⟩
  · rintro ⟨_,⟨f,g,pf,qg,rfl⟩,v⟩
    obtain ⟨u,t,e,_,_,k⟩ := ((h _).mp v).2
    obtain ⟨rfl,rfl⟩ := op_inj (M:=M) e
    rwa [pf.fun_eq,qg.fun_eq] at k
  · intro e
    obtain ⟨f,hf⟩ := hp
    obtain ⟨g,hg⟩ := hq
    exact ⟨_,⟨f,g,hf,hg,rfl⟩,(h _).mpr ⟨insidePair (graph_bound hf) (graph_bound hg),
      f,g,rfl,by rwa [hf.fun_eq],by rwa [hg.fun_eq],by rwa [hf.fun_eq,hg.fun_eq]⟩⟩

theorem respondI {s q : Fn M} (hs : Inside s) (hq : Inside q) :
    ∃ p : Fn M, Inside p ∧ p 0 = s (cp 0 0) ∧
      ∀ i, p i = s (cp i (history p q i)) := by
  let f := fun i h => cp h (cp (s (cp i h)) (q i))
  have e : Step f := fun i h =>
    h.cp (((FnV.fixed hs).call (i.cp h)).cp ((FnV.fixed hq).call i))
  let u := iter 0 f
  have v : Inside u := iterationIn e _
  let p := fun i => s (cp i (u i))
  have a : Inside p := graph_exists ((FnV.fixed hs).call
    ((Num.norm (V.root M)).cp ((FnV.fixed v).call (Num.norm (V.root M)))))
  have z : u 0 = 0 := iter_zero _ e
  refine ⟨p,a,congrArg s (congrArg (cp 0) z),fun i => ?_⟩
  rw [hist_calc a hq v z (fun _ => iter_succ _ e _) i]

def run (s : Fn M) (r : N M) :=
  iter 0 (fun i h => cp h (cp r (s (cp (cp i h) r))))
def output (s : Fn M) (r i : N M) := s (cp (cp i (run s r i)) r)

theorem runNum {s : Fn M} (hs : Inside s) (hi : Num A i) (hj : Num A j) :
    Num A (fun t => run s (i t) (j t)) := by
  apply Num.iter (s:=fun t n h => cp h (cp (i t) (s (cp (cp n h) (i t))))) (Num.const _) hj
  have n := Num.norm (V.last A)
  have h := Num.norm (V.last A.up)
  exact h.cp (hi.up.up.cp ((FnV.fixed hs).call ((n.up.cp h).cp hi.up.up)))

theorem outputFn {s : Fn M} (hs : Inside s) (hi : Num A i) :
    FnV A (fun t => output s (i t)) := by
  let j := Num.norm (V.last A)
  exact (FnV.fixed hs).call ((j.cp (runNum hs hi.up j)).cp hi.up)

theorem internalSelect (ad : AD M) (R : M.obj) (h : ∀ r : N M, ∃ x : Real M, Related R r x) :
    ∃ f : N M → Real M, RV (base M) (fun a => f (asN M a)) ∧ ∀ r, Related R r (f r) := by
  obtain ⟨W,sub,spec⟩ := chartGame (M:=M) R
  rcases ad W sub with ⟨s,hs,w⟩|⟨s,hs,w⟩
  · obtain ⟨x,hx⟩ := h (s (cp 0 0))
    obtain ⟨p,hp,p0,play⟩ := respondI hs (bitIn x)
    have e := (spec p (bit x) hp (bitIn x)).mp ((w p _ hp (bitIn x)
      (fun i => by rw [ite_eq_left trivial]; exact play i)).mpr trivial)
    have et : tape (bit x) = x :=
      Real.by_bit fun i => ((bitIn x).bit_tape i).trans (bit_bool _ _)
    exact (e (by rwa [p0,et])).elim
  · refine ⟨fun r => tape (output s r),(outputFn hs (Num.norm (V.root M))).tape,?_⟩
    intro r
    have hp : Inside (fun _ => r) := graph_exists (Num.const r)
    have hq : Inside (output s r) := (outputFn (A:=base M) hs (Num.const r)).internal M.empty
    let u := fun i h => cp h (cp r (s (cp (cp i h) r)))
    have e : Step u :=
      fun i h => h.cp ((Num.const r).cp ((FnV.fixed hs).call ((i.cp h).cp (Num.const r))))
    have play (i : N M) : output s r i = s (cp (cp i (history (fun _ => r) (output s r) i)) r) := by
      rw [hist_calc hp hq (iterationIn (f:=u) e 0) (iter_zero _ (s:=u) e)
        (fun j => iter_succ 0 (s:=u) e j) i]
      rfl
    exact Classical.byContradiction fun n =>
      (w _ _ hp hq (fun i => by rw [ite_eq_right id]; exact play i)).mp ((spec _ _ hp hq).mpr n)
end IU631FO
