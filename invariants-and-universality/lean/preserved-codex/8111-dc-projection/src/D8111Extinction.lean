import D8111Derivative

/-! Uniform extinction and a countable family of isolated domains. -/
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

variable {r : Real M} {p : Plays M} {f : Fn M}
def Full (r : Real M) (p : Plays M) (s : N M) :=
  Begins (trail s) (mixed p) ∧
    ∀ i, i ≤ countQ s → survives r (addr p) s (slot s i)
theorem fullD (r : Real M) (p : Plays M) (n : Num A i) : D A (fun t => Full r p (i t)) := by
  apply D.and (beginsD n.hi.lo (FnV.fixed (mixed_in p)))
  apply D.allN
  let m := Num.norm (V.last A)
  exact (m.le n.lo.up).imp
    (survivesD (RV.const r) (V.const _) n.up (slotD n.up m))

theorem full_impossible (h : Thin r) (p : Plays M) (s : N M) : ¬ Full r p s := by
  apply (uniform_bound h).induct (P:=fun a => ¬Full r p a) _ _ s
  · exact (fullD r p (Num.norm (V.root M))).neg
  rintro a ih ⟨b,c⟩
  obtain ⟨m,u,v,d,e,g⟩ := (derivative_eq _ _).mp (c 0 (zle _))
  obtain ⟨z,t,l,x,y⟩ := advance_queue b m.1 d
  apply ih z t
  refine ⟨l,fun i j => ?_⟩
  rw [t.1] at j
  rcases j with rfl|j
  · rw [y]
    exact g.2 z t
  rcases ltS.mp j with rfl|k
  · rw [x]
    exact e.2 z t
  rw [t.2.2.1 i k]
  exact ((derivative_eq _ _).mp (c (S i) (Sle.mpr k))).1.2 z t

def startState (M : Model.{u}) :=
  cp (0 : N M) (cp (nilW M) (tab 1 (fun _ => nilW M)))
theorem extinction (h : Thin r) (p : Plays M) :
    ¬survives r (addr p) (startState M) (nilW M) := by
  intro v
  apply full_impossible h p (startState M)
  constructor
  · intro i d
    simp only [trail,startState,lo_cp,hi_cp,len_nil] at d
    exact (lt0 i d).elim
  intro i l
  simp only [countQ,startState,lo_cp] at l
  rw [anti l (zle i)]
  have e : slot (startState M) 0 = nilW M := by
    simp only [slot,startState,hi_cp]
    exact look_tab (inside_const _) (next _)
  rwa [e]

def Long (r : Real M) (z : M.obj) (q w i v : N M) :=
  Pre w v ∧ i < lo v ∧ stageAt r z q v
def Isolated (r : Real M) (z : M.obj) (q w : N M) :=
  (¬ ∃ u v, Split w u v ∧ stageAt r z q u ∧ stageAt r z q v) ∧
  ∀ i, ∃ v, Long r z q w i v
def Domain (r : Real M) (z : M.obj) := ∃ q w, Isolated r z q w

theorem has_domain (h : Thin r) (u : Inside f) (b : Branch r (addr p) f) :
    Domain r (addr p) := by
  apply not_not.mp
  intro d
  have good (q : N M) : ∀ n, survives r (addr p) q (tab n f) := by
    apply (uniform_bound h).induct
      (P:=fun q => ∀ n, survives r (addr p) q (tab n f)) _ _ q
    · unfold Internal
      apply D.allN
      let n := Num.norm (V.last (base M))
      exact survivesD (RV.const _) (V.const _) (Num.norm (V.root M)).up (n.tab (FnV.fixed u))
    intro a ih n
    have t (j) : stageAt r (addr p) a (tab j f) :=
      ⟨b j,fun i e => ih i e j⟩
    apply survive_step
    refine ⟨t n,not_not.mp fun l => d ⟨a,tab n f,l,?_⟩⟩
    intro i
    let m := plus n (S i)
    exact ⟨tab m f,pre_tab u (leP _ _),by rw [lo_tab]; exact Sle.mp (leQ _ _),t m⟩
  exact extinction h p (by simpa only [empty_tab u] using good (startState M) 0)

end IU8111DC
