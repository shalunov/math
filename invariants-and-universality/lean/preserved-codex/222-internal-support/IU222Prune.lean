import IU222Rules
open IU16410 IU823FO IU823FO.Machine
noncomputable section
namespace IU222FO
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 1600000
set_option maxRecDepth 3500
variable {Γ : Type u} {A : Ctx M Γ}

variable {I F i H a A₀ r d : M.obj}

def Included (M : Model.{u}) (I F a H r : M.obj) :=
  ∀ x : Real M, Lives M I F a H r (degree x) → M.mem (degree x) (Output M I a H r)

def Outside (M : Model.{u}) (I F a H i r : M.obj) :=
  ∀ x : Real M, Lives M I F a H r (degree x) → Cone M (X M a r i) (degree x) → M.mem i F

def Shrink (M : Model.{u}) (I F a H i r : M.obj) :=
  M.mem i F → ∀ x : Real M, Lives M I F a H r (degree x) →
    Lives M I (erase M I i) a H r (degree x) → Lives M I (erase M F i) a H r (degree x)

theorem d_included {i f a h r : Γ → M.obj} (p : V A i) (q : V A f) (u : V A a)
    (v : V A h) (w : V A r) :
    D A (fun t => Included M (i t) (f t) (a t) (h t) (r t)) := by
  unfold Included Output
  repeat' first | with_reducible apply D.allR | fl1

theorem d_outside {i f a h j r : Γ → M.obj} (p : V A i) (q : V A f) (u : V A a)
    (v : V A h) (b : V A j) (w : V A r) :
    D A (fun t => Outside M (i t) (f t) (a t) (h t) (j t) (r t)) := by
  unfold Outside X row
  repeat' first | with_reducible apply D.allR | fl1

theorem d_shrink {i f a h j r : Γ → M.obj} (p : V A i) (q : V A f) (u : V A a)
    (v : V A h) (b : V A j) (w : V A r) :
    D A (fun t => Shrink M (i t) (f t) (a t) (h t) (j t) (r t)) := by
  unfold Shrink erase single
  repeat' first | with_reducible apply D.allR | fl1

theorem lives_keep (j : M.sub F I) (r t a H d : M.obj) :
    Lives M I F a H (splice M I F r t) d ↔ Lives M I F a H r d := by
  unfold Lives
  rw [keep_draw j]

/-- Freeze the whole retained tuple. On a good section choose a single
    finite output containing all the conditionally present degrees. -/
theorem outside_at (m : FairFacts M) (c : CountableIn M I) (h : FiniteOutput M I H)
    (hf : Head M I F) (inc : Typical M I (Included M I F a H)) (hi : M.mem i I) :
    Typical M I (Outside M I F a H i) := by
  by_cases e : M.mem i F
  · exact typical_all (fun _ _ _ _ _ => e)
  have y := diff_spec M I F
  have z := (section_iff m.sections c hf.1 y (P:=Included M I F a H)
    (by apply d_included <;> fo)).mp inc
  apply (section_iff m.sections c hf.1 y (P:=Outside M I F a H i)
    (by apply d_outside <;> fo)).mpr
  apply z.imp
  intro s _ good
  obtain ⟨t,_,ht⟩ := realize m (countable_sub c (fun _ v => ((y _).mp v).1)) good
  obtain ⟨u,v⟩ := h _ (draw_degrees M I a (splice M I F s t))
  apply (frozen_diffuse ((y _).mpr ⟨hi,e⟩) (row M a i) u v).subset
  intro b _ hn
  apply byContradiction
  intro ne
  apply hn
  intro x lx dom
  have a1 := ht x ((lives_keep hf.1 s t _ _ _).mpr ((lives_keep hf.1 s b _ _ _).mp lx))
  obtain ⟨w,hw,hw'⟩ := dom
  rw [X,splice_at hi,ite_eq_right e] at hw'
  exact (ne ⟨w,by rw [hw]; exact a1,hw'⟩).elim

def Good (M : Model.{u}) (I a H r : M.obj) :=
  (∀ d, M.mem d (Output M I a H r) → ∃ F, Head M I F ∧ Lives M I F a H r d) ∧
  (∀ i, M.mem i I → ∀ d, M.mem d (Output M I a H r) →
    ¬ Cone M (X M a r i) d → Lives M I (erase M I i) a H r d) ∧
  ∀ F, Head M I F → Included M I F a H r ∧
    ∀ i, M.mem i I → Outside M I F a H i r ∧ Shrink M I F a H i r

/-- Support is an equality of subsets of the internal index set. -/
def Exact (M : Model.{u}) (I F a r d : M.obj) :=
  ∀ i, M.mem i F ↔ M.mem i I ∧ Cone M (X M a r i) d

theorem exact_unique {G : M.obj} (u : Exact M I F a r d) (v : Exact M I G a r d) : F = G :=
  M.ext _ _ fun i => (u i).trans (v i).symm

/-- Remove every noncomputing row along an internal finite enumeration.
    The assertion used for induction quantifies over model sets only. -/
theorem prune (g : Good M I a H r) (x : Real M) (hx : M.mem (degree x) (Output M I a H r)) :
    ∃ F, Head M I F ∧ Lives M I F a H r (degree x) ∧ Exact M I F a r (degree x) := by
  obtain ⟨F,hf,p⟩ := g.1 _ hx
  obtain ⟨n,t,e⟩ := hf.2
  let P := fun k : N M => ∃ G, Head M I G ∧ M.sub G F ∧ Lives M I G a H r (degree x) ∧
    ∀ j, j < k → M.mem (read M t j.v) G → Cone M (X M a r (read M t j.v)) (degree x)
  have d : D (base M) (fun z => P (asN M z)) := by
    unfold P Sets.sub X row; fl222
  have b : P 0 := ⟨F,hf,fun _ v => v,p,fun _ v => (lt0 _ v).elim⟩
  have step (k) (u : P k) : P (S k) := by
    obtain ⟨G,hg,w,l,y⟩ := u
    let i := read M t k.v
    by_cases q : M.mem i G ∧ ¬ Cone M (X M a r i) (degree x)
    · have hi := hg.1 _ q.1
      have rm := (g.2.2 G hg).2 i hi |>.2 q.1 x l (g.2.1 i hi _ hx q.2)
      refine ⟨erase M G i,head_erase hg i,fun _ hj => w _ ((erase_spec _ _ _ _).mp hj).1,
        rm,fun j hj h' => ?_⟩
      obtain ⟨hj',ne⟩ := (erase_spec _ _ _ _).mp h'
      rcases ltS.mp hj with rfl|a'
      · exact (ne rfl).elim
      · exact y _ a' hj'
    · refine ⟨G,hg,w,l,fun j hj h' => ?_⟩
      rcases ltS.mp hj with rfl|a'
      · exact byContradiction (fun ne => q ⟨h',ne⟩)
      · exact y _ a' h'
  obtain ⟨G,hg,w,l,y⟩ := D.ind (r:=P) d b step n
  refine ⟨G,hg,l,fun i => ⟨fun hi => ⟨hg.1 i hi,?_⟩,fun u =>
    ((g.2.2 G hg).2 i u.1).1 x l u.2⟩⟩
  obtain ⟨j,hj,rfl⟩ := (e i).mp (w i hi)
  exact y _ hj hi
end IU222FO
