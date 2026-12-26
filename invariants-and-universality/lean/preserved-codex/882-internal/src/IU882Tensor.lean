import IU882RK
open IU16410 IU823FO Classical
noncomputable section
namespace IU882
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 1000000
set_option maxRecDepth 3000

variable {U V₀ W : M.obj}
def Test (M : Model.{u}) (U V₀ W A : M.obj) :=
  Big M U fun x => Big M V₀ fun y => Big M W fun z => M.mem (triple M x y z) A

theorem mem3 {x y z} (a : M.mem x (Q M)) (b : M.mem y (Q M)) (c : M.mem z (Q M)) :
    M.mem (triple M x y z) (Three M) := by
  obtain ⟨u,rfl⟩ := (q_spec _).mp a
  obtain ⟨v,rfl⟩ := (q_spec _).mp b
  obtain ⟨w,rfl⟩ := (q_spec _).mp c
  exact (three_spec _).mpr ⟨_,_,_,rfl⟩

theorem tensor (u : Ultra M (Q M) U) (v : Ultra M (Q M) V₀) (w : Ultra M (Q M) W) :
    ∃ T, Ultra M (Three M) T ∧ ∀ A, M.sub A (Three M) →
      (M.mem A T ↔ Test M U V₀ W A) := by
  apply makeUltra (Three M) (Test M U V₀ W)
  · unfold Test triple
    apply dBig; apply dBig; apply dBig; iq
  · exact u.all fun _ a => v.all fun _ b => w.all fun _ c => mem3 a b c
  · intro h
    obtain ⟨_,_,e⟩ := u.witness h
    obtain ⟨_,_,k⟩ := v.witness e
    obtain ⟨_,_,l⟩ := w.witness k
    exact M.empty_spec _ l
  · intro A B S a b f
    exact u.combine a b fun _ _ g h => v.combine g h fun _ _ i j =>
      w.combine i j fun _ _ => f _
  · intro A
    let p := fun x y z => M.mem (triple M x y z) A
    rcases u.decide (p:=fun x => Big M V₀ (fun y => Big M W (p x y)))
      (by unfold p triple; apply dBig; apply dBig; iq) with k|k
    · exact .inl k
    right
    apply u.mono k
    intro x hx nx
    apply v.mono ((v.decide (p:=fun y => Big M W (p x y))
      (by unfold p triple; apply dBig; iq)).resolve_left nx)
    intro y hy ny
    apply w.mono ((w.decide (p:=p x y) (by unfold p triple; iq)).resolve_left ny)
    exact fun z hz t => (diff_spec _ _ _).mpr ⟨mem3 hx hy hz,t⟩

def First (M : Model.{u}) (t : M.obj) := pick M.empty fun x => ∃ y, t = M.ordered x y
def Second (M : Model.{u}) (t : M.obj) := pick M.empty fun y => ∃ x, t = M.ordered x y
theorem first_ord (x y : M.obj) : First M (M.ordered x y) = x :=
  pick_spec (p:=fun a => ∃ b, M.ordered x y = M.ordered a b) ⟨y,rfl⟩
    (by rintro _ ⟨_,h⟩; exact (op_inj h).1.symm)
theorem second_ord (x y : M.obj) : Second M (M.ordered x y) = y :=
  pick_spec (p:=fun b => ∃ a, M.ordered x y = M.ordered a b) ⟨x,rfl⟩
    (by rintro _ ⟨_,h⟩; exact (op_inj h).2.symm)

variable {Γ : Type u} {G : Ctx M Γ} {r : Γ → M.obj}
theorem vFirst (h : V G r) : V G (fun a => First M (r a)) := by
  apply V.pick (r:=fun a x => ∃ y, r a = M.ordered x y) (V.const _)
  iq
theorem vSecond (h : V G r) : V G (fun a => Second M (r a)) := by
  apply V.pick (r:=fun a y => ∃ x, r a = M.ordered x y) (V.const _)
  iq

theorem one_marginal {T L : M.obj}
    (t : ∀ A, M.sub A (Three M) → (M.mem A T ↔ Test M U V₀ W A))
    (F : M.obj → M.obj) (d : V (base M) F)
    (m : ∀ x y z, M.mem x (Q M) → M.mem y (Q M) → M.mem z (Q M) →
      M.mem (F (triple M x y z)) (Q M))
    (e : ∀ A, M.sub A (Q M) → (M.mem A L ↔ Big M U fun x => Big M V₀ fun y =>
      Big M W fun z => M.mem (triple M x y z) (Three M) ∧ M.mem (F (triple M x y z)) A)) :
    Projects M (Three M) T (Q M) L := by
  have ht (x : M.obj) (h : M.mem x (Three M)) : M.mem (F x) (Q M) := by
    obtain ⟨a,b,c,rfl⟩ := (three_spec _).mp h
    exact m _ _ _ ((q_spec _).mpr ⟨_,rfl⟩) ((q_spec _).mpr ⟨_,rfl⟩) ((q_spec _).mpr ⟨_,rfl⟩)
  obtain ⟨g,hg,k⟩ := realize _ _ F d ht
  refine ⟨g,hg,fun A s => ?_⟩
  have eq (x y z) : M.mem (triple M x y z) (inv M (Three M) g A) ↔
      M.mem (triple M x y z) (Three M) ∧ M.mem (F (triple M x y z)) A := by
    rw [inv_spec]
    exact and_congr_right fun h => by rw [k _ h]
  rw [t _ (inv_sub _ _ _),e _ s]
  unfold Test Big
  simp only [eq]

theorem marginals (u : Ultra M (Q M) U) (v : Ultra M (Q M) V₀) (w : Ultra M (Q M) W) :
    ∃ T, Ultra M (Three M) T ∧
      (∀ A, M.sub A (Three M) → (M.mem A T ↔ Test M U V₀ W A)) ∧
      Projects M (Three M) T (Q M) U ∧
      Projects M (Three M) T (Q M) V₀ ∧ Projects M (Three M) T (Q M) W := by
  obtain ⟨T,h,t⟩ := tensor u v w
  refine ⟨T,h,t,?_,?_,?_⟩
  · apply one_marginal t _ (vFirst (V.root M))
    · intro x y z hx _ _; rwa [triple,first_ord]
    intro A s
    simp only [triple,first_ord]
    refine ⟨fun a => u.mono ((u.big_iff s).mpr a) fun _ hx ha =>
      v.all fun _ hy => w.all fun _ hz => ⟨mem3 hx hy hz,ha⟩,fun k => (u.big_iff s).mp ?_⟩
    apply u.mono k
    intro x _ l
    obtain ⟨_,_,b⟩ := v.witness l
    obtain ⟨_,_,_,c⟩ := w.witness b
    exact c
  · apply one_marginal t _ (vFirst (vSecond (V.root M)))
    · intro x y z _ hy _; rwa [triple,second_ord,first_ord]
    intro A s
    simp only [triple,second_ord,first_ord]
    refine ⟨fun a => u.all fun _ hx => v.mono ((v.big_iff s).mpr a) fun _ hy ha =>
      w.all fun _ hz => ⟨mem3 hx hy hz,ha⟩,fun k => (v.big_iff s).mp ?_⟩
    obtain ⟨_,_,l⟩ := u.witness k
    apply v.mono l
    intro _ _ b
    obtain ⟨_,_,_,c⟩ := w.witness b
    exact c
  · apply one_marginal t _ (vSecond (vSecond (V.root M)))
    · intro x y z _ _ hz; rwa [triple,second_ord,second_ord]
    intro A s
    simp only [triple,second_ord]
    refine ⟨fun a => u.all fun _ hx => v.all fun _ hy =>
      w.mono ((w.big_iff s).mpr a) fun _ hz ha => ⟨mem3 hx hy hz,ha⟩,
      fun k => (w.big_iff s).mp ?_⟩
    obtain ⟨_,_,l⟩ := u.witness k
    obtain ⟨_,_,b⟩ := v.witness l
    exact w.mono b fun _ _ => And.right
end IU882
