import IU13BNativeRule5ParseFreeGrammar
import IU13BNativeRule5RegisterFrameRows
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 28000000
open IU16410 IU16410.ZFCModel
namespace IU13B1.RankClock.Rule5.Scope
open _root_.IU13B1.RankClock.Rule5.Frame
variable {V : ZFCModel.{0}} {P Raw F Var e k i : V.obj}

theorem root_operand_iff {t a : V.obj} :
    rootOperand V (raw V e k i) t a ↔ edge V e t i a := by
  constructor
  · rintro ⟨e',k',i',_,rfl,eq,b⟩
    obtain ⟨ek,rfl⟩ := ordered_inj (M:=V) eq
    obtain ⟨rfl,rfl⟩ := ordered_inj (M:=V) ek
    exact b
  exact fun b => ⟨_,_,_,_,rfl,rfl,b⟩

theorem root_child_iff {t d : V.obj} :
    rootChild V (raw V e k i) t d ↔ ∃ j, d = raw V e k j ∧ edge V e t i j := by
  constructor
  · rintro ⟨e',k',i',j,_,rfl,eq,rfl,b⟩
    obtain ⟨ek,rfl⟩ := ordered_inj (M:=V) eq
    obtain ⟨rfl,rfl⟩ := ordered_inj (M:=V) ek
    exact ⟨j,rfl,b⟩
  exact fun ⟨j,h,b⟩ => ⟨e,k,i,j,_,rfl,rfl,h,b⟩

theorem decode_raw (sy : Syntax V P Raw) (cr : V.mem (raw V e k i) Raw) :
    V.Map e V.omega (V.power P) ∧ V.Map k V.omega V.omega ∧ V.mem i V.omega ∧
      ranked V (child V) e k ∧ grammar V V.omega (masks V) e := by
  obtain ⟨e',k',i',em,km,iw,eq,rank,g⟩ := (sy.2 _).mp cr
  obtain ⟨ek,rfl⟩ := ordered_inj (M:=V) eq
  obtain ⟨rfl,rfl⟩ := ordered_inj (M:=V) ek
  exact ⟨em,km,iw,rank,g⟩

theorem raw_successor (sy : Syntax V P Raw) (cr : V.mem (raw V e k i) Raw)
    {t j : V.obj} (rd : edge V e t i j) : V.mem (raw V e k j) Raw := by
  obtain ⟨em,km,_,rk,g⟩ := decode_raw sy cr
  exact (sy.2 _).mpr ⟨_,_,_,em,km,(edge_bounds sy.1 em rd).2.2,rfl,rk,g⟩

def SlotStep (V : ZFCModel.{0}) (Var F e k i j : V.obj) :=
  (∃ t a, V.mem t (tag V 5) ∧ edge V e t i a ∧ V.atPair Var a j) ∨
  (∃ b, (edge V e (tag V 5) i b ∨ edge V e (tag V 6) i b) ∧ V.atPair F (raw V e k b) j) ∨
  (∃ b, edge V e (tag V 7) i b ∧ V.atPair F (raw V e k b) (V.succ j))

theorem slot_step (free : RawFree V Raw Var F) (cr : V.mem (raw V e k i) Raw)
    {j : V.obj} (jw : V.mem j V.omega) (fj : V.atPair F (raw V e k i) j) :
    SlotStep V Var F e k i j := by
  rcases (free.2 _ _ cr jw).mp fj with
    ⟨t,tw,a,_,o,v⟩|⟨d,_,(l|r),f⟩|⟨d,_,n,_,u,rfl,f⟩
  · exact .inl ⟨t,a,tw,root_operand_iff.mp o,v⟩
  · obtain ⟨b,rfl,e⟩ := root_child_iff.mp l
    exact .inr (.inl ⟨b,.inl e,f⟩)
  · obtain ⟨b,rfl,e⟩ := root_child_iff.mp r
    exact .inr (.inl ⟨b,.inr e,f⟩)
  · obtain ⟨b,rfl,e⟩ := root_child_iff.mp u
    exact .inr (.inr ⟨b,e,f⟩)

theorem tag_eq {n m : Nat} : tag V n = tag V m ↔ n = m :=
  ⟨tag_inj,fun q => q ▸ rfl⟩

theorem tag_lt {n m : Nat} : V.mem (tag V n) (tag V m) ↔ n < m := by
  induction m with
  | zero => exact ⟨fun h => (V.laws.empty_spec _ h).elim,fun h => (Nat.not_lt_zero _ h).elim⟩
  | succ m ih =>
    change V.mem (tag V n) (V.succ (tag V m)) ↔ n < m + 1
    rw [V.mem_succ,ih,tag_eq]
    omega

theorem slot_bot (free : RawFree V Raw Var F) (cr : V.mem (raw V e k i) Raw)
    (row : Row V e i (fun _ _ => False)) :
    ∀ j, V.mem j V.omega → ¬ V.atPair F (raw V e k i) j := by
  intro j jw fj
  unfold Row at row
  have h := slot_step free cr jw fj
  simp [SlotStep,row] at h

theorem slot_atom (free : RawFree V Raw Var F) (cr : V.mem (raw V e k i) Raw)
    {a b : V.obj} (eq : Bool)
    (row : Row V e i (Bit (V:=V) (tag V (if eq then 0 else 2)) (tag V (if eq then 1 else 3)) a b)) :
    ∀ j, V.mem j V.omega → V.atPair F (raw V e k i) j → V.atPair Var a j ∨ V.atPair Var b j := by
  intro j jw fj
  unfold Row at row
  rcases slot_step free cr jw fj with ⟨t,x,_,ed,v⟩|⟨u,h,_⟩|⟨u,h,_⟩
  · rcases (row _ _).mp ed with ⟨_,rfl⟩|⟨_,rfl⟩
    · exact .inl v
    · exact .inr v
  · cases eq <;> simp [row,Bit,tag_eq] at h
  · cases eq <;> simp [row,Bit,tag_eq] at h

theorem slot_imp (free : RawFree V Raw Var F) (cr : V.mem (raw V e k i) Raw)
    {a b : V.obj} (row : Row V e i (Bit (V:=V) (tag V 5) (tag V 6) a b)) :
    ∀ j, V.mem j V.omega → V.atPair F (raw V e k i) j →
      V.atPair F (raw V e k a) j ∨ V.atPair F (raw V e k b) j := by
  intro j jw fj
  unfold Row at row
  rcases slot_step free cr jw fj with ⟨t,x,lt,ed,_⟩|⟨u,h,f⟩|⟨u,h,_⟩
  · rcases (row _ _).mp ed with ⟨rfl,_⟩|⟨rfl,_⟩ <;> simp [tag_lt] at lt
  · simp [row,Bit,tag_eq] at h
    exact h.elim (fun e => .inl (e ▸ f)) (fun e => .inr (e ▸ f))
  · simp [row,Bit,tag_eq] at h

theorem slot_all (free : RawFree V Raw Var F) (cr : V.mem (raw V e k i) Raw)
    {a : V.obj} (row : Row V e i (Bit (V:=V) (tag V 7) (tag V 7) a a)) :
    ∀ j, V.mem j V.omega → V.atPair F (raw V e k i) j →
      V.atPair F (raw V e k a) (V.succ j) := by
  intro j jw fj
  unfold Row at row
  rcases slot_step free cr jw fj with ⟨t,x,lt,ed,_⟩|⟨u,h,_⟩|⟨u,h,f⟩
  · rcases (row _ _).mp ed with ⟨rfl,_⟩|⟨rfl,_⟩ <;> simp [tag_lt] at lt
  · simp [row,Bit,tag_eq] at h
  · simp [row,Bit] at h
    exact h ▸ f

end IU13B1.RankClock.Rule5.Scope
