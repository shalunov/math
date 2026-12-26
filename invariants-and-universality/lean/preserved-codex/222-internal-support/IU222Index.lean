import IU222Deterministic
open IU16410 IU823FO IU823FO.Machine
noncomputable section
namespace IU222FO
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 1600000
set_option maxRecDepth 3500
variable {Γ : Type u} {A : Ctx M Γ}

def programIndex (n k : N M) (P : M.obj) :=
  cp n (cp k (history (val M P) (val M P) n))

/-- Natural indices even for programs of nonstandard length.  The key
    contains the program, the length and the output address only. -/
def Evaluated (r x : Real M) (i : N M) :=
  ∃ (n k : N M) (P F : M.obj), i = programIndex n k P ∧
    k < n ∧ Program M n P ∧ Execution (bit r) n P F ∧ bit x = entry M F k

theorem indexed_iff (r x : Real M) :
    (∃ i, Evaluated r x i) ↔ TLe x r := by
  rw [degree_order_iff]
  constructor
  · rintro ⟨_,n,k,P,F,_,e⟩
    exact ⟨_,n,k,P,F,rfl,e⟩
  · rintro ⟨_,n,k,P,F,_,e⟩
    exact ⟨_,n,k,P,F,rfl,e⟩

theorem indexed_unique {r x y : Real M} {i : N M}
    (hx : Evaluated r x i) (hy : Evaluated r y i) : x = y := by
  obtain ⟨n,k,P,F,rfl,hk,_,f,hx⟩ := hx
  obtain ⟨m,l,Q,G,d,_,_,g,hy⟩ := hy
  obtain ⟨rfl,h⟩ := cp_inj d
  obtain ⟨rfl,t⟩ := cp_inj h
  have e := (history_exact (fnVal M P) (fnVal M P) (fnVal M Q) (fnVal M Q) n).mp t
  have u := execution_unique (o:=bit r) (P:=P) (Q:=Q) (F:=F) (G:=G)
    (fun i hi => (e i hi).1) (fun i hi => (f i hi).2) (fun i hi => (g i hi).2) k hk
  exact Real.by_bit (congrFun (hx.trans (u.trans hy.symm)))

set_option maxHeartbeats 7000000 in
theorem definable_execution {o : Γ → Fn M} {j : Γ → N M} {P F : Γ → M.obj}
    (a : FnV A o) (b : Num A j) (c : V A P) (d : V A F) :
    D A (fun t => Execution (o t) (j t) (P t) (F t)) := by
  obtain ⟨v,hv,rfl⟩ := a.repr
  unfold Execution Row entry
  fx

theorem definable_evaluated {r x : Γ → Real M} {i : Γ → N M}
    (a : RV A r) (b : RV A x) (c : Num A i) :
    D A (fun t => Evaluated (r t) (x t) (i t)) := by
  unfold Evaluated programIndex Program Sets.atPair
  obtain ⟨v,hv,ev⟩ := a.bit.repr
  obtain ⟨w,hw,ew⟩ := b.bit.repr
  have dd : D A (fun t => ∃ (n k : N M) (P F : M.obj), i t = programIndex n k P ∧
      k < n ∧ Program M n P ∧ Execution (val M (v t)) n P F ∧ val M (w t) = entry M F k) := by
    unfold programIndex Program Sets.atPair entry
    repeat' first | with_reducible apply definable_execution | fo7
  exact dd.congr fun t => by rw [← congrFun ev t,← congrFun ew t]; rfl
end IU222FO
