import IU823Opcode
open IU16410
noncomputable section
namespace IU823FO
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 450000
set_option maxRecDepth 2500
variable {Γ Δ : Type u} {A : Ctx M Γ} {B : Ctx M Δ}
variable {p q : Γ → Prop} {f g : Γ → M.obj} {i j k : Γ → N M}
namespace Machine
variable {o t : Fn M} {F W : M.obj} {n : N M}

def Smallest (p : N M → Prop) (i : N M) := p i ∧ ∀ j, j < i → ¬ p j

theorem least {P : N M → Prop} (h : D (base M) (fun x => P (asN M x)))
    (e : ∃ i, P i) : ∃ i, Smallest P i := by
  obtain ⟨a,k⟩ := sep M.omega h
  have spec (i : N M) : M.mem i.v a ↔ P i := by rw [k,asN_v,and_iff_right i.ok]
  obtain ⟨i,hi⟩ := e
  obtain ⟨z,hz,u⟩ := M.foundation a (fun he => M.empty_spec _ (he ▸ (spec _).mpr hi))
  let n : N M := ⟨z,((k _).mp hz).1⟩
  exact ⟨n,(spec _).mp hz,fun j hj h' => u j.v hj ((spec j).mpr h')⟩
theorem Smallest.eq {P : N M → Prop} {i j} (h : Smallest P i) (k : Smallest P j) : i = j :=
  anti ((total _ _).resolve_right (fun e => h.2 _ e k.1))
       ((total _ _).resolve_right (fun e => k.2 _ e h.1))

/-- A program P is a graph from an internal initial segment into omega.
It contains only natural opcodes and natural operand indices. -/
def Program (M : Model.{u}) (n : N M) (P : M.obj) :=
  (∀ z, M.mem z P → ∃ i j : N M, i < n ∧ z = M.ordered i.v j.v) ∧
  (∀ i, i < n → ∃ j : N M, M.atPair P i.v j.v ∧
    ∀ x, M.atPair P i.v x → x = j.v)
def Execution (o : Fn M) (n : N M) (P F : M.obj) :=
  ∀ i, i < n → Graph (entry M F i) (read M F i.v) ∧
    Row o F i (val M P i) (entry M F i)

def Chosen (o : Fn M) (F : M.obj) (n : N M) (z : M.obj) :=
  ∃ i j : N M, i < n ∧ z = M.ordered i.v j.v ∧
    Smallest (fun r => Row o F i r (entry M F i)) j

theorem encode (ho : Inside o) (run : Runs o F n) :
    ∃ P, Program M n P ∧ Execution o n P F := by
  have d : D (base M) (Chosen o F n) := by
    unfold Chosen Smallest
    repeat' first | with_reducible apply rowD ho | fo4
  obtain ⟨P,e⟩ := sep (M.power (M.power M.omega)) d
  have chosen (i) (hi : i < n) : ∃ j : N M, M.atPair P i.v j.v ∧
      (∀ x, M.atPair P i.v x → x = j.v) ∧ Row o F i j (entry M F i) := by
    obtain ⟨_,W,hw,h⟩ := run i hi
    obtain ⟨j,v⟩ := least (P:=fun r => Row o F i r (entry M F i))
      (rowD ho F (Num.const _) (Num.norm (V.root _))) (rowExists hw h)
    refine ⟨j,(e _).mpr ⟨?_,i,j,hi,rfl,v⟩,fun x hx => ?_,v.1⟩
    · apply (M.power_spec _ _).mpr
      intro z hz
      rcases (M.pair_spec _ _ _).mp hz with rfl|rfl <;>
        apply (M.power_spec _ _).mpr <;> intro x hx <;>
        rcases (M.pair_spec _ _ _).mp hx with rfl|rfl <;> exact N.ok _
    · obtain ⟨a,b,_,eq,u⟩ := ((e _).mp hx).2
      obtain ⟨k,rfl⟩ := op_inj (M:=M) eq
      obtain rfl := N.ext k
      exact congrArg N.v (u.eq v)
  refine ⟨P,⟨fun z hz => ?_,fun i hi => ?_⟩,fun i hi => ?_⟩
  · obtain ⟨i,j,l,k,_⟩ := ((e _).mp hz).2
    exact ⟨i,j,l,k⟩
  · obtain ⟨j,h,u,_⟩ := chosen i hi
    exact ⟨j,h,u⟩
  · obtain ⟨j,h,u,b⟩ := chosen i hi
    have r : read M P i.v = j.v := pick_spec (p:=M.atPair P i.v) h u
    rw [val,r,asN_v]
    exact ⟨(run i hi).1,b⟩

theorem decode {P : M.obj} (h : Execution o n P F) : Runs o F n := by
  intro i hi
  obtain ⟨W,w⟩ := past_exists M F i
  exact ⟨(h _ hi).1,W,w,rowSound w (fun j hj => (h _ (trans hj hi)).1) (h _ hi).2⟩

/-- A code packs length, finite instruction array and distinguished output
register. No oracle responses or denotational tables are part of this code. -/
def Evaluates (o : Fn M) (code : M.obj) (t : Fn M) :=
  ∃ (n k : N M) (P F : M.obj),
    code = M.ordered n.v (M.ordered P k.v) ∧ k < n ∧ Program M n P ∧
    Execution o n P F ∧ t = entry M F k

theorem program_iff (ho : Inside o) :
    Computes o t ↔ ∃ code, Evaluates o code t := by
  rw [finite_execution ho]
  constructor
  · rintro ⟨F,n,W,u,w,z,hz,g⟩
    obtain ⟨P,p,r⟩ := encode ho u
    obtain ⟨k,hk,rfl⟩ := (w _).mp hz
    exact ⟨_,n,k,P,F,rfl,hk,p,r,g.fun_eq.symm⟩
  · rintro ⟨_,n,k,P,F,rfl,hk,_,h,rfl⟩
    obtain ⟨W,w⟩ := past_exists M F n
    exact ⟨F,n,W,decode h,w,_,(w _).mpr ⟨k,hk,rfl⟩,(h _ hk).1⟩

theorem degree_order_iff (a b : Real M) :
    TLe a b ↔ ∃ code, Evaluates (bit b) code (bit a) := program_iff (bitIn b)

end Machine
end IU823FO
