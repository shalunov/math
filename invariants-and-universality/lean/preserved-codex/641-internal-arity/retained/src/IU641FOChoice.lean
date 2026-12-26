import IU823Runs

/-! Countable choice for reals on the public pure-membership Model,
including nonstandard ω. Player I names a row on move zero. Player II
must play a stream whose binary tape belongs to the specified section. -/
open IU16410 IU823FO
noncomputable section
namespace IU641.FO
universe u
open Classical
set_option maxHeartbeats 1200000
set_option maxRecDepth 3600
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}

def IsSeq (x : N M → M.obj) (s : M.obj) :=
  ∀ z, M.mem z s ↔ ∃ i : N M, z = M.ordered i.v (x i)

theorem seq_read {x : N M → M.obj} {s : M.obj} (h : IsSeq x s) (i : N M) :
    read M s i.v = x i := by
  apply pick_spec (p := M.atPair s i.v)
  · exact (h _).mpr ⟨i,rfl⟩
  intro y hy
  obtain ⟨j,e⟩ := (h _).mp hy
  obtain ⟨l,r⟩ := op_inj (M:=M) e
  rwa [N.ext l]

theorem seq_exists {x : N M → M.obj}
    (d : V (base M) (fun z => x (asN M z))) : ∃ s, IsSeq x s := by
  obtain ⟨s,e⟩ := replace M.omega ((V.root _).ord d)
  refine ⟨s,fun z => (e z).trans ⟨?_,?_⟩⟩
  · rintro ⟨v,hv,rfl⟩
    exact ⟨⟨v,hv⟩,by rw [show asN M v = ⟨v,hv⟩ from asN_v ⟨_,hv⟩]⟩
  · rintro ⟨i,rfl⟩
    exact ⟨_,i.ok,by rw [asN_v]⟩

def Miss (f : M.obj) (p q : Fn M) :=
  ¬ M.mem (tape q).v (read M f (p 0).v)

theorem missD (f : M.obj) {p q : Γ → Fn M} (hp : FnV A p) (hq : FnV A q) :
    D A (fun a => Miss f (p a) (q a)) :=
  (hq.tape.v.mem ((V.const f).rd (hp.call (Num.const 0)).v)).neg

theorem payoff (M : Model.{u}) (f : M.obj) :
    ∃ W, (∀ z, M.mem z W → ∃ p q, pairPlay (M:=M) p q z) ∧
      ∀ p q : Fn M, Inside p → Inside q →
        ((∃ z, pairPlay p q z ∧ M.mem z W) ↔ Miss f p q) := by
  let T := M.power (M.power (M.power M.omega))
  let C := M.power (M.power T)
  let test (z) := ∃ s t, z = M.ordered s t ∧ Graph (val M s) s ∧
    Graph (val M t) t ∧ Miss f (val M s) (val M t)
  have d : D (base M) test := by
    unfold test
    repeat' first | with_reducible apply missD | fo6
  obtain ⟨W,hW⟩ := sep C d
  refine ⟨W,?_,fun p q hp hq => ⟨?_,?_⟩⟩
  · intro z hz
    obtain ⟨s,t,e,a,b,_⟩ := ((hW _).mp hz).2
    exact ⟨_,_,s,t,a,b,e⟩
  · rintro ⟨z,⟨s,t,a,b,rfl⟩,hz⟩
    obtain ⟨u,v,e,_,_,miss⟩ := ((hW _).mp hz).2
    obtain ⟨rfl,rfl⟩ := op_inj (M:=M) e
    rwa [a.fun_eq,b.fun_eq] at miss
  · intro miss
    obtain ⟨s,a⟩ := hp
    obtain ⟨t,b⟩ := hq
    refine ⟨_,⟨_,_,a,b,rfl⟩,(hW _).mpr ⟨?_,s,t,rfl,by rwa [a.fun_eq],
      by rwa [b.fun_eq],by rwa [a.fun_eq,b.fun_eq]⟩⟩
    apply (M.power_spec _ _).mpr
    intro z hz
    have hs : M.mem s T := graph_bound a
    have ht : M.mem t T := graph_bound b
    rcases (M.pair_spec _ _ _).mp hz with rfl|rfl <;>
      apply (M.power_spec _ _).mpr <;> intro w hw <;>
      rcases (M.pair_spec _ _ _).mp hw with rfl|rfl <;> assumption

def moveI (s q : Fn M) (i h : N M) := cp h (cp (s (cp i h)) (q i))
def moveII (s : Fn M) (a i h : N M) := cp h (cp a (s (cp (cp i h) a)))

theorem stepI {s q : Fn M} (hs : Inside s) (hq : Inside q) : Step (moveI s q) :=
  fun i h => h.cp (((FnV.fixed hs).call (i.cp h)).cp ((FnV.fixed hq).call i))

theorem stepII {s : Fn M} (hs : Inside s) (a : N M) : Step (moveII s a) :=
  fun i h => h.cp ((Num.const a).cp ((FnV.fixed hs).call ((i.cp h).cp (Num.const a))))

theorem runI {s q : Fn M} (hs : Inside s) (hq : Inside q) :
    ∃ p : Fn M, Inside p ∧ p 0 = s (cp 0 0) ∧
      ∀ i, p i = s (cp i (history p q i)) := by
  let H := iter 0 (moveI s q)
  have hh : Inside H := by
    apply graph_exists
    apply Num.iter (s:=fun _ => moveI s q) (Num.const _) (Num.norm (V.root M))
    exact stepI hs hq (Num.norm (V.last _).up) (Num.norm (V.last _))
  let p : Fn M := fun i => s (cp i (H i))
  have hp : Inside p := by
    apply graph_exists
    have n := Num.norm (V.root M)
    exact (FnV.fixed hs).call (n.cp ((FnV.fixed hh).call n))
  have e : H 0 = 0 := iter_zero _ (stepI hs hq)
  refine ⟨p,hp,by unfold p; rw [e],fun i => ?_⟩
  rw [hist_calc hp hq hh e (fun k => iter_succ _ (stepI hs hq) k) i]

def answer (s : Fn M) (a : N M) : Fn M :=
  fun i => s (cp (cp i (iter 0 (moveII s a) i)) a)

theorem answerV {s : Fn M} {a : Γ → N M} (hs : Inside s) (ha : Num A a) :
    FnV A (fun x => answer s (a x)) := by
  have n := Num.norm (V.last A)
  apply (FnV.fixed hs).call
  apply Num.cp _ ha.up
  apply Num.cp n
  apply Num.iter (s:=fun x => moveII s (a x.1)) (Num.const _) n
  let i := Num.norm (V.last A.up).up
  let h := Num.norm (V.last A.up.up)
  exact h.cp (ha.up.up.up.cp ((FnV.fixed hs).call ((i.cp h).cp ha.up.up.up)))

theorem runII {s : Fn M} (hs : Inside s) (a : N M) :
    Inside (fun _ => a) ∧ Inside (answer s a) ∧ ∀ i, answer s a i =
      s (cp (cp i (history (fun _ => a) (answer s a) i)) a) := by
  have hp : Inside (fun _ => a) := graph_exists (Num.const a)
  have hq := (answerV hs (Num.const (A:=base M) a)).internal M.empty
  have hh : Inside (iter 0 (moveII s a)) := by
    apply graph_exists
    apply Num.iter (s:=fun _ => moveII s a) (Num.const _) (Num.norm (V.root M))
    exact stepII hs a (Num.norm (V.last _).up) (Num.norm (V.last _))
  refine ⟨hp,hq,fun i => ?_⟩
  rw [hist_calc hp hq hh (iter_zero _ (stepII hs a)) (fun k => iter_succ _ (stepII hs a) k) i]
  rfl

/-- The sections are read from one internal graph. The witness is a
single internal graph of binary reals, even for nonstandard M. -/
theorem countable_choice_reals (M : Model.{u}) (ad : AD M) (f : M.obj)
    (nonempty : ∀ i : N M, ∃ r : Real M, M.mem r.v (read M f i.v)) :
    ∃ r : N M → Real M, (∃ s, IsSeq (fun i => (r i).v) s) ∧
      ∀ i, M.mem (r i).v (read M f i.v) := by
  obtain ⟨W,hw,e⟩ := payoff M f
  rcases ad W hw with ⟨s,hs,win⟩|⟨s,hs,win⟩
  · obtain ⟨r,hr⟩ := nonempty (s (cp 0 0))
    obtain ⟨p,hp,p0,play⟩ := runI hs (bitIn r)
    have miss := (e p _ hp (bitIn r)).mp
      ((win _ _ hp (bitIn r) (by simpa only [ite_true] using play)).mpr trivial)
    have same : tape (bit r) = r := Real.by_bit fun i =>
      ((bitIn r).bit_tape i).trans (bit_bool r i)
    unfold Miss at miss
    rw [p0,same] at miss
    exact (miss hr).elim
  · refine ⟨fun i => tape (answer s i),seq_exists (answerV hs (Num.norm (V.root M))).tape.v,?_⟩
    intro i
    obtain ⟨hp,hq,play⟩ := runII hs i
    apply Classical.byContradiction
    intro no
    exact (win _ _ hp hq (by simpa only [ite_false] using play)).mp ((e _ _ hp hq).mpr no)

end IU641.FO
