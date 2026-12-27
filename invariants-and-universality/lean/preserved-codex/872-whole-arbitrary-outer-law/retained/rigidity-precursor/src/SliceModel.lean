import MarkMatching
import IU823Sem

namespace IU872.ZF.To823
noncomputable section
universe u
variable {V : Type u} {E : V → V → Prop}
set_option maxHeartbeats 3600000
set_option maxRecDepth 5000

theorem pure_holds (p : IU16410.Formula) {X : Type u} [Context V X]
    (s : X → Nat → V) (hs : ∀ i, Ref (fun x => s x i)) :
    Pure E (fun x => p.holds E (s x)) := by
  induction p generalizing X with
  | eq i j => exact Pure.eq (hs i) (hs j)
  | mem i j => exact Pure.mem (hs i) (hs j)
  | bot =>
    have hf : (fun x => ¬ s x 0 = s x 0) = (fun _ : X => False) := by
      funext x
      exact propext ⟨fun e => e rfl,False.elim⟩
    have t := Pure.neg (Pure.eq (E:=E) (hs 0) (hs 0))
    rw [hf] at t
    exact t
  | imp p q a b => exact Pure.imp (a s hs) (b s hs)
  | all p ih =>
    change Pure E (fun x => ∀ y, p.holds E (IU16410.push y (s x)))
    apply Pure.all
    apply ih (fun z : X × V => IU16410.push z.2 (s z.1))
    intro i
    cases i with
    | zero => exact Ref.last
    | succ i => exact (hs i).prev

variable (z : ZFAD E)

include z in
theorem separate823 (p : IU16410.Formula) (s : Nat → V) (a : V) :
    ∃ b, ∀ x, E x b ↔ E x a ∧ p.holds E (IU16410.push x s) := by
  have h := pure_holds (E:=E) p (fun x : V => IU16410.push x s) (by
    intro i
    cases i with
    | zero => exact Ref.root
    | succ _ => exact Ref.param)
  obtain ⟨φ,w⟩ := h.code
  obtain ⟨b,r⟩ := z.sep a φ
  exact ⟨b,fun x => (r x).trans (and_congr_right fun _ => w x)⟩

include z in
theorem replace823 (p : IU16410.Formula) (s : Nat → V) (a : V)
    (funct : ∀ x, E x a → ∃ y, p.holds E (IU16410.push y (IU16410.push x s)) ∧
      ∀ b, p.holds E (IU16410.push b (IU16410.push x s)) → b = y) :
    ∃ b, ∀ y, E y b ↔ ∃ x, E x a ∧ p.holds E (IU16410.push y (IU16410.push x s)) := by
  have h := pure_holds (E:=E) p (fun v : V × V => IU16410.push v.2 (IU16410.push v.1 s))
    (by
      intro i
      cases i with
      | zero => exact Ref.last
      | succ i =>
        cases i with
        | zero => exact Ref.root.prev
        | succ _ => exact Ref.param)
  obtain ⟨φ,w⟩ := h.code
  obtain ⟨b,t⟩ := z.replace a φ (by
    intro x hx
    obtain ⟨y,e,u⟩ := funct _ hx
    exact ⟨y,(w (x,y)).mpr e,fun t ht => u t ((w (x,t)).mp ht)⟩)
  refine ⟨b,fun y => (t y).trans ?_⟩
  constructor
  · rintro ⟨x,hx,e⟩
    exact ⟨x,hx,(w (x,y)).mp e⟩
  · rintro ⟨x,hx,e⟩
    exact ⟨x,hx,(w (x,y)).mpr e⟩

def face : IU823FO.Model.{u} where
  obj := V
  mem := E
  empty := z.ops.zero
  pair := z.ops.pair
  sUnion := z.ops.union
  power := z.ops.pow
  app f i := IU823FO.pick z.ops.zero (fun y => z.ops.App f i y)
  omega := z.ops.N
  omegaOne := z.ops.zero
  omegaTwo := z.ops.zero
  K := z.ops.zero
  ext := fun _ _ h => z.ext h
  empty_spec := fun _ => z.model.empty
  pair_spec := fun _ _ _ => z.model.pair
  union_spec := fun _ _ => z.model.union
  power_spec := fun _ _ => z.model.pow
  infinity := ⟨z.model.ind,fun _ h => z.model.least h⟩
  foundation := by
    intro a ne
    apply z.foundation
    exact Classical.byContradiction (fun no =>
      ne (z.ext fun x => ⟨fun hx => (no ⟨x,hx⟩).elim,fun e => (z.model.empty e).elim⟩))
  separation := separate823 z
  replacement := replace823 z

def Reads (r : IU823FO.Real (face z)) (x : V) :=
  E x z.model.tape ∧ ∀ i : IU823FO.N (face z), z.ops.App x i.v (IU823FO.bit r i).v

open scoped Classical in
theorem bit_value (r : IU823FO.Real (face z)) (i : IU823FO.N (face z)) :
    (IU823FO.bit r i).v = if E i.v r.v then z.ops.succ z.ops.zero else z.ops.zero := by
  classical
  by_cases e : (face z).mem i.v r.v
  · rw [IU823FO.bit,ite_eq_left e,ite_eq_left (show E i.v r.v from e)]; rfl
  · rw [IU823FO.bit,ite_eq_right e,ite_eq_right (show ¬ E i.v r.v from e)]; rfl

theorem tape_real {x : V} (hx : E x z.model.tape) :
    ∃ r : IU823FO.Real (face z), Reads z r x := by
  let M := z.ops
  let h := z.model
  obtain ⟨A,e⟩ := h.sep M.N (fun i => M.App x i (M.succ M.zero)) (by zf_form)
  let r : IU823FO.Real (face z) := ⟨A,fun _ a => ((e _).mp a).1⟩
  refine ⟨r,hx,?_⟩
  intro i
  rw [bit_value z r i]
  by_cases c : E i.v r.v
  · rw [ite_eq_left c]
    exact ((e _).mp c).2
  · rw [ite_eq_right c]
    obtain ⟨b,hb,ib,_⟩ := (h.space_iff.mp hx).2 _ i.ok
    rcases h.coin_case hb with a|a
    · exact a ▸ ib
    · exact (c ((e _).mpr ⟨i.ok,a ▸ ib⟩)).elim

theorem real_tape (r : IU823FO.Real (face z)) : ∃ x, Reads z r x := by
  let M := z.ops
  let h := z.model
  let t := fun i b => (E i r.v ∧ b = M.succ M.zero) ∨ (¬ E i r.v ∧ b = M.zero)
  obtain ⟨x,f,e⟩ := h.function M.N M.two t (by change M.FO (fun a : V × V =>
    (M.E a.1 r.v ∧ a.2 = M.succ M.zero) ∨ (¬ M.E a.1 r.v ∧ a.2 = M.zero)); zf_form) (by
      intro i _
      by_cases c : E i r.v
      · exact ⟨_,h.one_bit,.inl ⟨c,rfl⟩,fun _ _ q => (q.resolve_right (fun a => a.1 c)).2⟩
      · exact ⟨_,h.zero_bit,.inr ⟨c,rfl⟩,fun _ _ q => (q.resolve_left (fun a => c a.1)).2⟩)
  refine ⟨x,h.space_iff.mpr f,?_⟩
  intro i
  rw [bit_value z r i]
  by_cases c : E i.v r.v
  · rw [ite_eq_left c]; exact (e _ _).mpr ⟨i.ok,h.one_bit,.inl ⟨c,rfl⟩⟩
  · rw [ite_eq_right c]; exact (e _ _).mpr ⟨i.ok,h.zero_bit,.inr ⟨c,rfl⟩⟩

end
end IU872.ZF.To823
