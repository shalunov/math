import K852Measurable
open IU16410 IU823FO IU821FO Classical
noncomputable section
namespace IU852FO
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 1400000
set_option maxRecDepth 3500
variable {Γ : Type u} {A : Ctx M Γ}
variable {x y : Γ → Real M} {i j : Γ → N M}
open IU851 (times UnitValue Adds)
local infixl:70 " ⊗ " => prod
local infixl:65 " ⊞ " => plus
variable {P Q T : Real M → Prop} {G μ : M.obj} {C : Real M} {k : N M} {h : Fn M}

def LawThreshold (M : Model.{u}) (μ G : M.obj) (n m : N M) :=
  Upper M (read M μ (event (Above M G n m))) 1 (pow (S (S n)))
def LawQuantiles (M : Model.{u}) (μ G : M.obj) (h : Fn M) :=
  ∀ n, Machine.Smallest (LawThreshold M μ G n) (h n)

theorem lawThresholdD (μ G : M.obj) : SeqDef M (LawThreshold M μ G) := by
  let F := fun u => Above M G (lo u) (hi u)
  have d : ChoiceDef M F := fun n x => aboveD G n.lo n.hi x
  intro Γ A i j u v
  have r := upperD ((V.const μ).rd (eventD d (u.cp v))) (Num.const 1)
    (stretchD (Num.const 1) u.s.s)
  simpa only [F,lo_cp,hi_cp,LawThreshold,pow] using r

theorem upper_thin (law : IU851.Fair M μ) (p : Region M P) (b : BSet P) (t : Thin P k) :
    Upper M (read M μ (event P)) 1 (pow k) := by
  obtain ⟨E,e,u⟩ := t
  apply below_cover law.1 b (open_measurable E k) _ (open_upper law e)
  intro z
  rw [mem_event p,mem_event (openR E k)]
  exact fun h => ⟨h.1,u _ h.2⟩

theorem law_least (ad : AD M) (law : IU851.Fair M μ) (c : Borel G C) :
    ∃ h, Inside h ∧ LawQuantiles M μ G h := by
  have d : SeqDef M (LawThreshold M μ G) := lawThresholdD _ _
  have e (n) : ∃ m, LawThreshold M μ G n m := by
    obtain ⟨m,v⟩ := small_tail (f:=fun a => coordinate M G a n) ad
      (fun a => (coordinateD M G a).call (Num.const _)) (S (S n))
    exact ⟨m,upper_thin law (fun a => aboveD G (Num.const _) (Num.const _) a)
      (measurable_above c n m) v⟩
  refine ⟨fun n => minim (LawThreshold M μ G n),graph_exists ?_,fun n =>
    min_spec (SeqDef.row d n) (e n)⟩
  exact minD (P:=fun a => LawThreshold M μ G (asN M a))
    (d (Num.norm (V.root M)).up (Num.norm (V.last _)))

theorem upper_either (law : IU851.BorelProb M μ)
    (p : Region M P) (q : Region M Q) (t : Region M T) (a : BSet P) (b : BSet Q)
    (e : ∀ x, T x ↔ P x ∨ Q x) (u : Upper M (read M μ (event P)) 1 (pow (S k)))
    (v : Upper M (read M μ (event Q)) 1 (pow (S k))) :
    Upper M (read M μ (event T)) 1 (pow k) := by
  let R := fun x => Q x ∧ ¬P x
  have r : Region M R := fun x => (q x).and (p x).neg
  have s : BSet R := measurable_inter q (fun x => (p x).neg) b (measurable_neg p a)
  have sub : M.sub (event R) (event Q) := by
    intro z; rw [mem_event r,mem_event q]; exact fun h => ⟨h.1,h.2.1⟩
  have w := below_cover law s b sub v
  have z := event_add law p r t a s (fun _ h j => j.2 h) (by
    intro x; rw [e]
    exact ⟨fun y => y.elim Or.inl (fun l =>
      if g : P x then .inl g else .inr ⟨l,g⟩),fun y => y.imp id And.left⟩)
  intro i j nj g
  have h := upper_add z (pow_pos _) u w i j nj g
  rw [pow,stretch_s,mulP,Pmul] at h
  exact (split_lt _ _).resolve_right fun y => nlt (sum_mono y y) h

def Over (M : Model.{u}) (G : M.obj) (h : Fn M) (n : N M) := Above M G n (h n)
def Window (M : Model.{u}) (G : M.obj) (h : Fn M) (k i : N M) (a : Real M) :=
  ∃ n, k ≤ n ∧ n < k ⊞ i ∧ Over M G h n a
def Later (M : Model.{u}) (G : M.obj) (h : Fn M) (k : N M) (a : Real M) :=
  ∃ n, k ≤ n ∧ Over M G h n a

theorem overD (G : M.obj) (r : Inside h) : ChoiceDef M (Over M G h) :=
  fun n v => aboveD G n ((FnV.fixed r).call n) v
theorem windowD (G : M.obj) (r : Inside h) (u : Num A i) (v : Num A j) (t : RV A x) :
    D A (fun a => Window M G h (i a) (j a) (x a)) := by
  apply D.exN
  let n := Num.norm (V.last A)
  exact (u.up.le n).and ((n.lt (u.add v).up).and (overD G r n t.up))
theorem winR (G : M.obj) (r : Inside h) (k i : N M) : Region M (Window M G h k i) :=
  fun t => windowD G r (Num.const _) (Num.const _) t
theorem laterD (G : M.obj) (r : Inside h) : ChoiceDef M (Later M G h) := by
  intro Γ A i x u v
  apply D.exN
  let n := Num.norm (V.last A)
  exact (u.up.le n).and (overD G r n v.up)

theorem window_borel (c : Borel G C) (r : Inside h) (k i : N M) : BSet (Window M G h k i) := by
  let F := fun n a => (k ≤ n ∧ n < k ⊞ i) ∧ Over M G h n a
  have d : ChoiceDef M F := fun n x =>
    (((Num.const _).le n).and (n.lt (Num.const _))).and (overD G r n x)
  apply measurable_union d _ (winR _ r k i)
  · intro a; unfold Window F; simp only [and_assoc]
  exact fun n => restrict_const (fun x => overD G r (Num.const _) x) (measurable_above c n _) _
end IU852FO
