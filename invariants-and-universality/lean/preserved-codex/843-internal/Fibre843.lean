import IU823Functions

/-! A bound for one fibre, with every order, index and graph internal.
No uniform assignment of enumerations is used. -/
open IU823FO IU16410 Classical
noncomputable section
namespace IU843FO
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 1500000
set_option maxRecDepth 3000

def Bdd (f h : Fn M) : Prop := ∃ i : N M, ∀ n, i ≤ n → f n ≤ h n

def FiberIndex (M : Model.{u}) (q y e : M.obj) : Prop :=
  (∀ z, M.mem z e → ∃ t, M.atPair q t y ∧ ∃ i : N M, z = M.ordered t i.v) ∧
  (∀ t, M.atPair q t y → ∃ i : N M, M.atPair e t i.v ∧
    ∀ j : N M, M.atPair e t j.v → j = i) ∧
  (∀ t s i, M.atPair e t i → M.atPair e s i → t = s)

def CountableOnto (M : Model.{u}) (Y q : M.obj) : Prop :=
  ∀ y, M.mem y Y → (∃ t, M.atPair q t y) ∧ ∃ e, FiberIndex M q y e

def Maps (M : Model.{u}) (X Y f : M.obj) : Prop :=
  (∀ z, M.mem z f → ∃ t y, M.mem t X ∧ M.mem y Y ∧ z = M.ordered t y) ∧
  (∀ t, M.mem t X → ∃ y, M.atPair f t y ∧ ∀ y', M.atPair f t y' → y' = y)

theorem Maps.read_spec {X Y f t : M.obj} (hf : Maps M X Y f) (ht : M.mem t X) :
    M.mem (read M f t) Y ∧ M.atPair f t (read M f t) := by
  obtain ⟨y,hy,u⟩ := hf.2 _ ht
  rw [IU823FO.read,pick_spec (p:=M.atPair f t) hy u]
  obtain ⟨a,b,_,hb,h⟩ := hf.1 _ hy
  exact ⟨(op_inj (M:=M) h).2.symm ▸ hb,hy⟩

def digits (M : Model.{u}) (g t : M.obj) := val M (read M g t)

def MapBaire (M : Model.{u}) (A g : M.obj) : Prop :=
  (∀ z, M.mem z g → ∃ t, M.mem t A ∧ z = M.ordered t (read M g t)) ∧
  (∀ t, M.mem t A → M.atPair g t (read M g t) ∧
    Graph (digits M g t) (read M g t))

def ContinuousOn (M : Model.{u}) (A g : M.obj) : Prop :=
  MapBaire M A g ∧ ∀ t, M.mem t A → ∀ n : N M, ∃ l : N M, ∀ s, M.mem s A →
    (∀ j : N M, j < l → (M.mem j.v s ↔ M.mem j.v t)) → digits M g s n = digits M g t n

def AtClass (M : Model.{u}) (q A g y : M.obj) (h : Fn M) : Prop :=
  ∀ t, M.mem t A → M.atPair q t y → Bdd (digits M g t) h

def Below (M : Model.{u}) (e A g : M.obj) (n l b : N M) : Prop :=
  ∀ i : N M, i < l → ∀ t, M.mem t A → M.atPair e t i.v → digits M g t n ≤ b

theorem finite_max {q y e : M.obj} (he : FiberIndex M q y e)
    (A g : M.obj) (n l : N M) : ∃ b, Below M e A g n l b := by
  apply D.ind (r:=fun l => ∃ b, Below M e A g n l b) _ _ _ l
  · unfold Below digits Sets.atPair
    fd
  · exact ⟨0, fun i hi => (lt0 i hi).elim⟩
  intro k ih
  obtain ⟨b,hb⟩ := ih
  by_cases h : ∃ t, M.mem t A ∧ M.atPair e t k.v
  · obtain ⟨s,_,hs⟩ := h
    obtain ⟨c,hc,hd⟩ : ∃ c, b ≤ c ∧ digits M g s n ≤ c := by
      rcases total b (digits M g s n) with h|h
      · exact ⟨_,h,IU823FO.refl _⟩
      · exact ⟨_,IU823FO.refl _,le_of_lt h⟩
    refine ⟨c,?_⟩
    intro i hi t ht te
    rcases ltS.mp hi with rfl|hi
    · rwa [he.2.2 t s _ te hs]
    exact ll (hb _ hi _ ht te) hc
  refine ⟨b,?_⟩
  intro i hi t ht te
  rcases ltS.mp hi with rfl|hi
  · exact (h ⟨_,ht,te⟩).elim
  exact hb _ hi _ ht te

def first (P : N M → Prop) : N M := pick 0 fun i => P i ∧ ∀ j, j < i → ¬ P j

theorem first_spec {P : N M → Prop} (d : D (base M) (fun x => P (asN M x)))
    (h : ∃ n, P n) : P (first P) ∧ ∀ j, j < first P → ¬ P j := by
  obtain ⟨a,ha⟩ := sep M.omega d
  have iffN (i : N M) : M.mem i.v a ↔ P i := by rw [ha,asN_v,and_iff_right i.ok]
  obtain ⟨n,hn⟩ := h
  obtain ⟨x,hx,least⟩ := M.foundation a (fun e => M.empty_spec n.v (e ▸ (iffN _).mpr hn))
  let i : N M := ⟨x,((ha _).mp hx).1⟩
  have hi : P i ∧ ∀ j, j < i → ¬ P j :=
    ⟨(iffN i).mp hx,fun j hj p => least _ hj ((iffN j).mpr p)⟩
  unfold first
  rw [pick_spec (p:=fun k => P k ∧ ∀ j, j < k → ¬ P j) hi (by
    intro j hj
    exact anti ((total _ _).resolve_right (fun e => hj.2 _ e hi.1))
      ((total _ _).resolve_right (fun e => hi.2 _ e hj.1)))]
  exact hi

theorem one_fibre {q y e : M.obj} (he : FiberIndex M q y e)
    (A g : M.obj) : ∃ h : Fn M, Inside h ∧ AtClass M q A g y h := by
  let H : Fn M := fun n => first (Below M e A g n (S n))
  refine ⟨H,graph_exists ?_,?_⟩
  · unfold H first
    apply Num.pick
    unfold Below digits Sets.atPair
    fd
  intro t ht tq
  obtain ⟨i,hi,_⟩ := he.2.1 _ tq
  refine ⟨i,fun n hn => ?_⟩
  have d : D (base M) (fun x => Below M e A g n (S n) (asN M x)) := by
    unfold Below digits Sets.atPair
    fd
  exact (first_spec (P:=Below M e A g n (S n)) d (finite_max he A g n (S n))).1
    i (ltS.mpr hn) t ht hi

end IU843FO
