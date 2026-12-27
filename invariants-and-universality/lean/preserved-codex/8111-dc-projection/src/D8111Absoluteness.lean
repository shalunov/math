import D8111Arithmetic

/-! The search is absolute for equal-omega transitive inclusions.
Use the rank graph for one direction and the actual accepting
sequence for the other. -/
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

variable {I : Model.{u}}
namespace Inclusion
variable (E : Inclusion I M)

theorem front_eq (K m : N I) :
    E.num ((playBasis I).front (decoded (leftSeq (look K))) m) =
    (playBasis M).front (decoded (leftSeq (look (E.num K)))) (E.num m) := by
  have v := left_in (lookup_in K)
  have u := left_in (lookup_in (E.num K))
  have shape {J : Model.{u}} (f : Fn J) (h : Inside f) (j : N J) :
      (playBasis J).front (decoded f) j = cp (tab j (leftSeq f)) (tab j (rightSeq f)) := by
    change pairPrefix J (decoded f) j = _
    simp only [pairPrefix,decoded,fst_pair,snd_pair,(left_in h).graph.fun_eq,
      (right_in h).graph.fun_eq]
  rw [shape _ v,shape _ u,E.cp_eq]
  rw [cp_iff]
  constructor
  · apply E.tab_eq (left_in v)
    intro i
    simp only [leftSeq,E.lo_eq,E.look_eq]
  apply E.tab_eq (right_in v)
  intro i
  simp only [rightSeq,leftSeq,E.hi_eq,E.lo_eq,E.look_eq]

theorem check_eq (r : Real I) (K w i : N I) :
    localCheck (E.real r) (look (E.num K)) (E.num w) (E.num i) ↔
      localCheck r (look K) w i := by
  simp only [localCheck,Check,reason,CylTest,pos,rightSeq,← E.zero,← E.one,
    ← E.tag_eq,← E.hi_eq,← E.lo_eq,← E.pred_eq,← E.child_eq,← E.look_eq,
    ← E.front_eq,ne_eq,E.eqN,E.ltN]

theorem width_eq (r : Real I) (w i : N I) :
    E.num (width r w i) = width (E.real r) (E.num w) (E.num i) := by
  simp only [width,depth,E.succ,E.cp_eq,E.lo_eq,E.pred_eq,E.hi_eq,E.tag_eq,E.child_eq,E.zero]

theorem viable_eq (r : Real I) (K : N I) :
    Viable (E.real r) (E.num K) ↔ Viable r K := by
  apply and_congr
  · simp only [nilW,pos,rightSeq,ne_eq,← E.zero,← E.cp_eq,← E.lo_eq,← E.look_eq,
      ← E.hi_eq,E.eqN,E.ltN]
  rw [E.allN]
  apply forall_congr'
  intro w
  rw [E.allN]
  exact forall_congr' fun i => by rw [← E.width_eq,← E.lo_eq,E.leN,E.check_eq]

theorem search_eq (r : Real I) (a b : N I) :
    Search (E.real r) (E.num a) (E.num b) ↔ Search r a b := by
  apply and_congr _ (E.viable_eq _ _)
  unfold Extends Pre
  rw [← E.lo_eq,← E.lo_eq,E.leN,E.ltN,E.allN]
  simp only [E.ltN,← E.look_eq,E.eqN]

theorem pushes_rank {r : Real I} {G : I.obj} (d : Decreases r G) :
    Decreases (E.real r) (E.map G) := by
  intro i j h
  obtain ⟨a,rfl⟩ := E.onto i
  obtain ⟨b,rfl⟩ := E.onto j
  change M.mem (read M _ (E.map b.v)) (read M _ (E.map a.v))
  rw [← E.read_eq,← E.read_eq,E.mem]
  exact d a b ((E.search_eq r a b).mp h)

theorem pushes_path {r : Real I} {f : Fn I} (u : Inside f) (h : Accepts r f) :
    ∃ g : Fn M, Inside g ∧ Accepts (E.real r) g := by
  let g := val M (E.map (graphOf f))
  have v : Inside g := fnVal _ _
  have e (i) : E.num (f i) = g (E.num i) := by
    have t := E.val_eq (graphOf f) i
    rwa [u.graph.fun_eq] at t
  refine ⟨g,v,accepts_of_limit v ?_⟩
  intro m
  obtain ⟨n,rfl⟩ := E.onto m
  refine ⟨tab (E.num n) g,by rw [lo_tab]; exact refl _,own_tab v _,?_⟩
  rw [← E.tab_eq u e,E.viable_eq]
  exact viable_of_accepts u h (own_tab u n)

theorem absolute_search (r : Real I) :
    InductiveOrder (Search r) ↔ InductiveOrder (Search (E.real r)) := by
  constructor
  · intro h
    obtain ⟨G,d⟩ := ranking_exists h
    exact ranked_induction (E.pushes_rank d.decreases)
  intro h
  apply (empty_order r).mp
  rintro ⟨f,u,d⟩
  exact (empty_order _).mpr h (E.pushes_path u d)

theorem absolute_empty (r : Real I) (a : Well r) (b : Well (E.real r)) :
    (¬∃ p : Plays I, eval (playBasis I) r (addr p)) ↔
    (¬∃ p : Plays M, eval (playBasis M) (E.real r) (addr p)) := by
  rw [nonempty_iff a,nonempty_iff b,empty_order,empty_order,E.absolute_search]

end Inclusion
end IU8111DC
