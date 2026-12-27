import IU8101Continue

open IU16410 IU823FO IU8111 Classical
noncomputable section
namespace IU8101.FO
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
set_option maxHeartbeats 3200000
set_option maxRecDepth 6000

namespace Category
variable {X Dm C R E W O U L x y z t : M.obj} {h n m : N M}
open ProductSpace

variable {P Z : M.obj → Prop}

def HeadBorel (M : Model.{u}) (X Dm E : M.obj) (n : N M) (U : M.obj) :=
  M.sub U (Q M X E (initial M n.v)) ∧
  (product M X Dm (initial M n.v)).Borel (fun r => M.mem (q M X E (initial M n.v) r.val) U)
def Cylinder (M : Model.{u}) (X Dm C E : M.obj) (n : N M) (U : M.obj) :=
  HeadBorel M X Dm E n U ∧ Meager M X Dm C (initial M n.v)
    (fun r => M.mem (q M X E (initial M n.v) r) U)

/-- Arbitrary internal sequence of prefix lengths and quotient events.
Coverage is pointwise on Q. -/
def Covered (M : Model.{u}) (X Dm C E : M.obj) (P : M.obj → Prop) :=
  ∃ f G, Inside (M:=M) f ∧ On M M.omega G ∧
    (∀ i : N M, Cylinder M X Dm C E (f i) (read M G i.v)) ∧
    ∀ t, M.mem t (Q M X E M.omega) → P t →
      ∃ i : N M, M.mem (rest M (initial M (f i).v) t) (read M G i.v)

theorem cover_of {f : N M → N M} {G : N M → M.obj}
    (a : Num (base M) (fun z => f (asN M z)))
    (b : V (base M) (fun z => G (asN M z))) (u : ∀ i, Cylinder M X Dm C E (f i) (G i))
    (e : ∀ t, M.mem t (Q M X E M.omega) → P t →
      ∃ i, M.mem (rest M (initial M (f i).v) t) (G i)) : Covered M X Dm C E P := by
  obtain ⟨T,t⟩ := IU641.FO.seq_exists (x:=G) b
  refine ⟨f,T,graph_exists a,(on_omega _ _).mpr ?_,fun i => ?_,fun z hz h => ?_⟩
  · rw [show (fun i : N M => read M T i.v) = G from funext (IU641.FO.seq_read t)]
    exact t
  · rw [IU641.FO.seq_read t]
    exact u i
  obtain ⟨i,w⟩ := e z hz h
  exact ⟨i,by rwa [IU641.FO.seq_read t]⟩

theorem Covered.mono (v : Covered M X Dm C E P)
    (w : ∀ t, M.mem t (Q M X E M.omega) → Z t → P t) : Covered M X Dm C E Z := by
  obtain ⟨f,G,a,b,c,h⟩ := v
  exact ⟨f,G,a,b,c,fun t ht u => h _ ht (w t ht u)⟩

theorem Cylinder.covered (v : Cylinder M X Dm C E n U) :
    Covered M X Dm C E (fun t => M.mem (rest M (initial M n.v) t) U) :=
  cover_of (f:=fun _ => n) (G:=fun _ => U) (Num.const n) (V.const U) (fun _ => v)
    (fun _ _ t => ⟨0,t⟩)

theorem Covered.union (u : Covered M X Dm C E P) (v : Covered M X Dm C E Z) :
    Covered M X Dm C E (fun z => P z ∨ Z z) := by
  obtain ⟨f,G,⟨F,a⟩,_,k,w⟩ := u
  obtain ⟨g,H,⟨R,b⟩,_,l,r⟩ := v
  let j := Num.norm (V.root M)
  let n := fun i : N M => if lo i = 0 then val M F (hi i) else val M R (hi i)
  let m := fun i : N M => if lo i = 0 then read M G (hi i).v else read M H (hi i).v
  apply cover_of (f:=n) (G:=m)
  · exact Num.cond (j.lo.eq (Num.const 0)) (Num.val (V.const _) j.hi) (Num.val (V.const _) j.hi)
  · exact V.ite (j.lo.eq (Num.const 0)) ((V.const _).rd j.hi.v) ((V.const _).rd j.hi.v)
  · intro i
    unfold n m
    by_cases h : lo i = 0
    · rw [ite_eq_left h,ite_eq_left h,a.val_eq]
      exact k _
    rw [ite_eq_right h,ite_eq_right h,b.val_eq]
    exact l _
  intro t ht h
  rcases h with h|h
  · obtain ⟨i,e⟩ := w _ ht h
    refine ⟨cp 0 i,?_⟩
    unfold n m
    rwa [lo_cp,hi_cp,ite_eq_left rfl,ite_eq_left rfl,a.val_eq]
  obtain ⟨i,e⟩ := r _ ht h
  refine ⟨cp (S 0) i,?_⟩
  unfold n m
  rwa [lo_cp,hi_cp,ite_eq_right (sn _),ite_eq_right (sn _),b.val_eq]

theorem quotientV (X E : M.obj) {I : Γ → M.obj} (a : V A I) :
    V A (fun z => Q M X E (I z)) := by
  have b : V A (fun z => tab M (I z) fun i => classes M (read M X i) (read M E i)) := by
    unfold tab
    apply V.pick (V.const _)
    repeat' first | with_reducible apply classesV | fo2
  unfold Q Part On
  apply V.pick (V.const _)
  fo
  exact b.up.up.up

def Failed (M : Model.{u}) (X Dm C E W L : M.obj) (h n m : N M) :=
  Chart.part M (Q M X E (initial M m.v)) fun t =>
    h ≤ n ∧ n < m ∧ ¬ Success M X Dm C E W L n m t

theorem failedV (X Dm C E W L : M.obj) (h : N M) {i j : Γ → N M}
    (u : Num A i) (v : Num A j) :
    V A (fun z => Failed M X Dm C E W L h (i z) (j z)) := by
  unfold Failed Chart.part
  apply V.pick (V.const _)
  apply D.all
  let t := V.last A.up
  exact (t.mem (V.last _).up).iff ((t.mem (quotientV _ _ (prefixV v.up.up.v))).and
    (((Num.const h).le u.up.up).and ((u.up.up.lt v.up.up).and
      (successD _ _ _ _ _ _ u.up.up v.up.up t).neg)))

theorem failed_spec (M : Model.{u}) (X Dm C E W L : M.obj) (h n m : N M) (t : M.obj) :
    M.mem t (Failed M X Dm C E W L h n m) ↔ M.mem t (Q M X E (initial M m.v)) ∧
      h ≤ n ∧ n < m ∧ ¬ Success M X Dm C E W L n m t :=
  Chart.part_spec ((((Num.const h).le (Num.const n))).and (((Num.const n).lt (Num.const m)).and
    (successD _ _ _ _ _ _ (Num.const n) (Num.const m) (V.root M)).neg)) _
end Category
end IU8101.FO
