import IU622Joint
open IU16410 IU823FO Classical
noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3200000
set_option maxRecDepth 8000
universe u
namespace IU622F
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
variable {i j k l r : Γ → N M} {f g : Γ → M.obj}

/-- Prefixes are tested at all natural lengths in the model. -/
def Perfect (M : Model.{u}) (C P : M.obj) :=
  M.sub P C ∧ (∃ x, M.mem x P) ∧
  (∀ x, M.mem x C → (∀ n : N M, ∃ y, M.mem y P ∧ IU622.Agree (native M) x y n.v) →
     M.mem x P) ∧
  (∀ x, M.mem x P → ∀ n : N M, ∃ y, M.mem y P ∧ y ≠ x ∧ IU622.Agree (native M) x y n.v)

theorem addr_agree {C x y : M.obj} (hc : CantorDomain M C) (hx : M.mem x C)
    (hy : M.mem y C) (n : N M) :
    addr M x n = addr M y n ↔ IU622.Agree (native M) x y n.v := by
  have u := (cantor_graph (realOf M x)).fun_eq
  have v := (cantor_graph (realOf M y)).fun_eq
  have a := agree_bits (M:=M) (x:=realOf M x) (y:=realOf M y) n
  rw [cantor_real ((hc _).mp hx)] at u
  rw [cantor_real ((hc _).mp hy)] at v
  rw [cantor_real ((hc _).mp hx),cantor_real ((hc _).mp hy)] at a
  rw [addr_eq,u,v,a]

def live (M : Model.{u}) (C F x : M.obj) (n b : N M) :=
  ∀ l : N M, ∃ t, M.mem t C ∧ addr M t n = b ∧
    addr M (read M F t) l = addr M x l

def descend (M : Model.{u}) (C F x : M.obj) (n b : N M) :=
  if live M C F x (S n) (cp 0 b) then cp 0 b else cp 1 b

def walk (M : Model.{u}) (C F x : M.obj) := iter 0 (descend M C F x)

theorem step_descend (C F x : M.obj) : Step (descend M C F x) := by
  intro Γ A i j a b
  unfold descend live addr stack
  fx

theorem live_child {C F x : M.obj} (hc : CantorDomain M C) {n b : N M}
    (h : live M C F x n b) : live M C F x (S n) (descend M C F x n b) := by
  unfold descend
  split
  · assumption
  rename_i h₀
  have bad : ∃ k, ¬∃ t, M.mem t C ∧ addr M t (S n) = cp 0 b ∧
      addr M (read M F t) k = addr M x k := Classical.not_forall.mp h₀
  obtain ⟨k,no⟩ := bad
  intro l
  obtain ⟨t,ht,e,q⟩ := h (plus k l)
  have p : val M t n ≠ 0 := by
    intro z
    exact no ⟨t,ht,by rw [addr_s,z,e],(addr_eq _).mpr
      (fun i hi => (addr_eq _).mp q i (tll hi (leP k l)))⟩
  have one : val M t n = 1 := (val_binary ((hc _).mp ht) n).1.symm.trans (ite_eq_right p)
  exact ⟨t,ht,by rw [addr_s,one,e],(addr_eq _).mpr
    (fun i hi => (addr_eq _).mp q i (tll hi (leQ k l)))⟩

theorem numWalk (C F x : M.obj) (hn : Num A i) :
    Num A (fun a => walk M C F x (i a)) := by
  unfold walk
  apply Num.iter (Num.const 0) hn
  apply step_descend <;> fo

theorem live_path {C F x : M.obj} (hc : CantorDomain M C)
    (root : live M C F x 0 0) :
    ∃ z, M.mem z C ∧ ∀ n, live M C F x n (addr M z n) := by
  let a := fun i => lo (walk M C F x (S i))
  have ha : Inside a := graph_exists (by
    unfold a
    apply Num.lo
    apply numWalk <;> fo)
  let z := cantor (tape a)
  have hz : M.mem z C := (hc _).mpr (cantor_ok _)
  have s : Step (descend M C F x) := step_descend (M:=M) C F x
  have eq : ∀ n : N M, addr M z n = walk M C F x n := by
    apply D.ind (r:=fun n => addr M z n = walk M C F x n)
    · apply Num.eq
      · unfold addr stack; fx
      · apply numWalk; fo
    · exact (iter_zero _ (s:=fun i w => cp (val M z i) w)
          (by intro Γ A i j p q; exact (Num.val (V.const _) p).cp q)).trans (iter_zero _ s).symm
    · intro n ih
      rw [addr_s,ih,show val M z = bit (tape a) from (cantor_graph _).fun_eq,ha.bit_tape]
      unfold a walk
      rw [iter_succ _ s]
      unfold descend
      split <;> simp
  refine ⟨z,hz,?_⟩
  apply D.ind (r:=fun n => live M C F x n (addr M z n))
  · unfold live addr stack; fx
  · rw [eq,walk,iter_zero _ s]; exact root
  · intro n ih
    rw [eq,walk,iter_succ _ s]
    rw [eq,walk] at ih
    exact live_child hc ih

end IU622F
