import IUActualRelativeLevelGraph

/-! An intrinsic numbering of the existing syntax, with the arity included.
Walk the diagonals of the natural grid. Each step inserts one earlier
value into another. The least index removes duplicate presentations. -/
noncomputable section
namespace IU.CardinalFoundation.Relative.Internal
open FirstOrder FirstOrder.Language Inside
open scoped Ordinal
universe u
attribute [local instance] structureOnX

namespace Numbering

def advance : ℕ × ℕ → ℕ × ℕ
  | (0,b) => (b+1,0)
  | (a+1,b) => (a,b+1)

def grid : ℕ → ℕ × ℕ
  | 0 => (0,0)
  | n+1 => advance (grid n)

theorem bounds (n : ℕ) : (grid n).1 ≤ n ∧ (grid n).2 ≤ n := by
  induction n with
  | zero => exact ⟨le_rfl,le_rfl⟩
  | succ n ih =>
    rw [grid]
    match h : grid n with
    | (0,b) => rw [h] at ih; exact ⟨Nat.succ_le_succ ih.2,Nat.zero_le _⟩
    | (a+1,b) =>
      rw [h] at ih
      exact ⟨(Nat.le_succ a).trans (ih.1.trans (Nat.le_succ n)),Nat.succ_le_succ ih.2⟩

theorem diagonal (a b n : ℕ) (h : grid n = (a+b,0)) : grid (n+b) = (a,b) := by
  induction b generalizing a with
  | zero => exact h
  | succ b ih =>
    rw [Nat.add_succ,grid,ih (a+1) (by rw [Nat.add_right_comm]; exact h)]
    rfl

theorem reaches (a b : ℕ) : ∃ n, grid n = (a,b) := by
  have start (k : ℕ) : ∃ n, grid n = (k,0) := by
    induction k with
    | zero => exact ⟨0,rfl⟩
    | succ k ih =>
      obtain ⟨n,h⟩ := ih
      refine ⟨n+k+1,?_⟩
      rw [grid,diagonal 0 k n (by simpa using h)]
      rfl
  obtain ⟨n,h⟩ := start (a+b)
  exact ⟨_,diagonal a b n h⟩

def value : ℕ → ZFSet.{u}
  | 0 => ∅
  | n+1 => insert (value (grid n).1) (value (grid n).2)
termination_by n => n
decreasing_by
  · exact Nat.lt_succ_of_le (bounds n).1
  · exact Nat.lt_succ_of_le (bounds n).2

def Covered (x : ZFSet.{u}) := ∃ k, value k = x

theorem base : Covered (∅ : ZFSet.{u}) := ⟨0,by rw [value]⟩

theorem Covered.ins {x y : ZFSet.{u}} (hx : Covered x) (hy : Covered y) :
    Covered (insert x y) := by
  obtain ⟨i,rfl⟩ := hx
  obtain ⟨j,rfl⟩ := hy
  obtain ⟨n,e⟩ := reaches i j
  exact ⟨n+1,by rw [value,e]⟩

theorem Covered.pair {x y : ZFSet.{u}} (hx : Covered x) (hy : Covered y) :
    Covered (ZFSet.pair x y) :=
  (hx.ins base).ins ((hx.ins (hy.ins base)).ins base)

theorem num (n : ℕ) : Covered (numeral.{u} n) := by
  induction n with
  | zero => simpa [numeral] using base.{u}
  | succ n ih => rw [next_num]; exact ih.ins ih

theorem varCode {m k : ℕ} (t : language.Term (Fin m ⊕ Fin k)) : Covered (operand.{u} t) := by
  cases t with
  | func r => exact Empty.elim r
  | var i => cases i <;> exact (num _).pair (num _)

theorem syntaxCovered {m k : ℕ} (φ : language.BoundedFormula (Fin m) k) : Covered (syntaxCode.{u} φ) := by
  induction φ with
  | falsum => exact (num _).pair ((num _).pair (num _))
  | equal a b => exact (num _).pair ((varCode a).pair (varCode b))
  | rel r t =>
    cases r
    · exact (num _).pair ((varCode (t 0)).pair (varCode (t 1)))
    · exact (num _).pair ((varCode (t 0)).pair (varCode (t 0)))
  | imp _ _ ih jh => exact (num _).pair (ih.pair jh)
  | all _ ih => exact (num _).pair (((num _).pair (num _)).pair ih)

def transition (c d a b : ZFSet.{u}) :=
  (c = ∅ ∧ a = insert d d ∧ b = ∅) ∨ (c = insert a a ∧ b = insert d d)

theorem pred_eq {x : ZFSet.{u}} {n : ℕ} (h : insert x x = numeral (n+1)) :
    x = numeral n := by
  have t : x ∈ numeral (n+1) := h ▸ ZFSet.mem_insert_iff.mpr (Or.inl rfl)
  obtain ⟨i,hi⟩ := mem_nat.mp t
  rw [hi,← next_num,num_eq] at h
  rw [hi,Nat.succ.inj h]

theorem trans_iff (p : ℕ × ℕ) (a b : ZFSet.{u}) :
    transition (numeral p.1) (numeral p.2) a b ↔
      a = numeral (advance p).1 ∧ b = numeral (advance p).2 := by
  have z : numeral.{u} 0 = ∅ := by simp [numeral]
  have ne (x : ZFSet.{u}) : insert x x ≠ ∅ :=
    fun h => ZFSet.notMem_empty x (h ▸ ZFSet.mem_insert_iff.mpr (Or.inl rfl))
  rcases p with ⟨_|i,j⟩
  · simp only [transition,advance,z,Ne.symm (ne _),false_and,or_false,true_and,next_num]
  · change transition (numeral (i+1)) (numeral j) a b ↔ a = numeral i ∧ b = numeral (j+1)
    constructor
    · rintro (⟨h,_⟩|⟨h,hb⟩)
      · rw [next_num] at h
        exact (ne _ h).elim
      · exact ⟨pred_eq h.symm,hb.trans (next_num _).symm⟩
    · rintro ⟨rfl,rfl⟩
      exact .inr ⟨next_num _,next_num _⟩

end Numbering

open Numbering

namespace World
variable (W : World.{u})

def project (S i x : ZFSet.{u}) := ∃ a b : W.X, key i a.val b.val x ∈ S

def output (S c d x : ZFSet.{u}) : Prop :=
  ∃ y z : W.X, W.project S c y.val ∧ W.project S d z.val ∧ x = insert y.val z.val

def recordStep (S i a b x : ZFSet.{u}) : Prop :=
  (i = ∅ ∧ a = ∅ ∧ b = ∅ ∧ x = ∅) ∨
  ∃ j c d v : W.X, i = insert j.val j.val ∧ key j.val c.val d.val v.val ∈ S ∧
    transition c.val d.val a b ∧ W.output S c.val d.val x

def computation (S : ZFSet.{u}) : Prop :=
  ∀ i a b x : W.X, key i.val a.val b.val x.val ∈ S → W.recordStep S i.val a.val b.val x.val

def enumerates (i x : ZFSet.{u}) : Prop :=
  ∃ S : W.X, W.computation S.val ∧ W.project S.val i x

def number (i x : ZFSet.{u}) : Prop :=
  i ∈ (ω : Ordinal).toZFSet ∧ W.enumerates i x ∧ ∀ j : W.X, j.val ∈ i → ¬ W.enumerates j.val x

theorem value_mem (n : ℕ) : value n ∈ W.X := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => rw [value]; exact W.empty
    | succ n =>
      rw [value]
      exact W.ins (ih _ (Nat.lt_succ_of_le (bounds n).1)) (ih _ (Nat.lt_succ_of_le (bounds n).2))

theorem computed {S : ZFSet.{u}} (hs : W.computation S) (n : ℕ) (a b x : W.X)
    (h : key (numeral n) a.val b.val x.val ∈ S) :
    (a.val = numeral (grid n).1 ∧ b.val = numeral (grid n).2) ∧ x.val = value n := by
  induction n using Nat.strong_induction_on generalizing a b x with
  | h n ih =>
    rcases hs ⟨_,W.num n⟩ a b x h with ⟨e,ha,hb,hx⟩ | ⟨j,c,d,v,e,hj,t,y,z,hy,hz,hx⟩
    · change numeral n = (∅ : ZFSet.{u}) at e
      have z0 : numeral.{u} 0 = ∅ := by simp [numeral]
      obtain rfl := numeral_injective (e.trans z0.symm)
      rw [value,grid]
      exact ⟨⟨ha.trans z0.symm,hb.trans z0.symm⟩,hx⟩
    · change numeral n = insert j.val j.val at e
      cases n with
      | zero =>
        have h0 : j.val ∈ numeral 0 := e.symm ▸ ZFSet.mem_insert_iff.mpr (Or.inl rfl)
        simp [numeral] at h0
      | succ n =>
        rw [pred_eq e.symm] at hj
        obtain ⟨⟨hc,hd⟩,_⟩ := ih n (Nat.lt_succ_self _) c d v hj
        rw [hc,hd] at t
        rw [hc] at hy
        rw [hd] at hz
        obtain ⟨r,s,hr⟩ := hy
        obtain ⟨p,q,hp⟩ := hz
        refine ⟨(trans_iff (grid n) _ _).mp t,?_⟩
        rw [hx,(ih _ (Nat.lt_succ_of_le (bounds n).1) r s y hr).2,
          (ih _ (Nat.lt_succ_of_le (bounds n).2) p q z hp).2,value.eq_2 n]

theorem enumerates_iff (n : ℕ) (x : W.X) : W.enumerates (numeral n) x.val ↔ x.val = value n := by
  constructor
  · rintro ⟨S,hs,a,b,h⟩
    exact (W.computed hs n a b x h).2
  · intro hx
    let row (i : Fin (n+1)) : ZFSet.{u} :=
      key (numeral i) (numeral (grid i).1) (numeral (grid i).2) (value i)
    let S := ZFSet.range row
    have hs : S ∈ W.X := W.finite_graph row (fun i =>
      W.pair (W.pair (W.num _) (W.num _)) (W.pair (W.num _) (W.value_mem _)))
    have has (i : ℕ) (hi : i ≤ n) :
        key (numeral i) (numeral (grid i).1) (numeral (grid i).2) (value i) ∈ S :=
      ZFSet.mem_range.mpr ⟨⟨i,Nat.lt_succ_of_le hi⟩,rfl⟩
    have pro (i : ℕ) (hi : i ≤ n) : W.project S (numeral i) (value i) :=
      ⟨⟨_,W.num _⟩,⟨_,W.num _⟩,has i hi⟩
    refine ⟨⟨S,hs⟩,?_,hx.symm ▸ pro n le_rfl⟩
    intro i a b y h
    obtain ⟨⟨j,hj⟩,he⟩ := ZFSet.mem_range.mp h
    simp only [row,key,ZFSet.pair_inj] at he
    rw [← he.1.1,← he.1.2,← he.2.1,← he.2.2]
    cases j with
    | zero =>
      left
      simp only [grid,value,numeral,Nat.cast_zero,Ordinal.toZFSet_zero,and_self]
    | succ j =>
      have le : j ≤ n := (Nat.le_succ _).trans (Nat.le_of_lt_succ hj)
      exact .inr ⟨⟨_,W.num j⟩,⟨_,W.num _⟩,⟨_,W.num _⟩,⟨_,W.value_mem _⟩,next_num j,
        has j le,(trans_iff (grid j) _ _).mpr ⟨rfl,rfl⟩,⟨_,W.value_mem _⟩,⟨_,W.value_mem _⟩,
        pro _ ((bounds j).1.trans le),pro _ ((bounds j).2.trans le),value.eq_2 j⟩

theorem number_iff (i x : W.X) : W.number i.val x.val ↔
    ∃ n : ℕ, i.val = numeral n ∧ x.val = value n ∧ ∀ j < n, x.val ≠ value j := by
  constructor
  · rintro ⟨hi,h,l⟩
    obtain ⟨n,e⟩ := mem_ω.mp hi
    rw [e] at h l
    exact ⟨n,e,(W.enumerates_iff n x).mp h,fun j hj t =>
      l ⟨_,W.num j⟩ (mem_nat.mpr ⟨⟨j,hj⟩,rfl⟩) ((W.enumerates_iff j x).mpr t)⟩
  · rintro ⟨n,e,h,l⟩
    rw [e]
    refine ⟨numeral_mem_omega n,(W.enumerates_iff n x).mpr h,?_⟩
    intro j hj t
    obtain ⟨a,ha⟩ := mem_nat.mp hj
    rw [ha] at t
    exact l _ a.prop ((W.enumerates_iff a x).mp t)

theorem number_exists (x : W.X) (h : Covered x.val) : ∃ i : W.X, W.number i.val x.val := by
  classical
  have e : ∃ n : ℕ, x.val = value n := by obtain ⟨n,hn⟩ := h; exact ⟨n,hn.symm⟩
  exact ⟨⟨_,W.num (Nat.find e)⟩,(W.number_iff _ _).mpr
    ⟨_,rfl,Nat.find_spec e,fun _ hj => Nat.find_min e hj⟩⟩

theorem number_unique (i j x : W.X) (h : W.number i.val x.val) (g : W.number j.val x.val) :
    i = j := by
  obtain ⟨a,r,s,t⟩ := (W.number_iff i x).mp h
  obtain ⟨b,u,v,w⟩ := (W.number_iff j x).mp g
  obtain l | rfl | l := lt_trichotomy a b
  · exact (w _ l s).elim
  · exact Subtype.ext (r.trans u.symm)
  · exact (t _ l v).elim

theorem number_inj (i x y : W.X) (h : W.number i.val x.val) (g : W.number i.val y.val) :
    x = y := by
  obtain ⟨a,r,s,_⟩ := (W.number_iff i x).mp h
  obtain ⟨b,u,v,_⟩ := (W.number_iff i y).mp g
  obtain rfl := numeral_injective (r.symm.trans u)
  exact Subtype.ext (s.trans v.symm)

end World

namespace DP
variable {I : Type} {s i a b x c d : Fn.{u} I}

theorem transition (hc : DF c) (hd : DF d) (ha : DF a) (hb : DF b) :
    DP (I := I) (fun W v => Numbering.transition (c W v) (d W v) (a W v) (b W v)) :=
  ((hc.eq DF.zero).and ((ha.eq (hd.ins hd)).and (hb.eq DF.zero))).or
    ((hc.eq (ha.ins ha)).and (hb.eq (hd.ins hd)))

theorem project (hs : DF s) (hi : DF i) (hx : DF x) :
    DP (I := I) (fun W v => W.project (s W v) (i W v) (x W v)) := by
  have j := (DF.var.{u} (I := I ⊕ Fin 1) (.inr 0)).up
  have k := DF.var.{u} (I := (I ⊕ Fin 1) ⊕ Fin 1) (.inr 0)
  exact ((hi.up.up.key j k hx.up.up).mem hs.up.up).ex.ex

theorem output (hs : DF s) (hc : DF c) (hd : DF d) (hx : DF x) :
    DP (I := I) (fun W v => W.output (s W v) (c W v) (d W v) (x W v)) := by
  have y := (DF.var.{u} (I := I ⊕ Fin 1) (.inr 0)).up
  have z := DF.var.{u} (I := (I ⊕ Fin 1) ⊕ Fin 1) (.inr 0)
  exact ((project hs.up.up hc.up.up y).and ((project hs.up.up hd.up.up z).and
    (hx.up.up.eq (y.ins z)))).ex.ex

theorem recordStep (hs : DF s) (hi : DF i) (ha : DF a) (hb : DF b) (hx : DF x) :
    DP (I := I) (fun W v => W.recordStep (s W v) (i W v) (a W v) (b W v) (x W v)) := by
  have j := (DF.var.{u} (I := I ⊕ Fin 1) (.inr 0)).up.up.up
  have r := (DF.var.{u} (I := (I ⊕ Fin 1) ⊕ Fin 1) (.inr 0)).up.up
  have t := (DF.var.{u} (I := ((I ⊕ Fin 1) ⊕ Fin 1) ⊕ Fin 1) (.inr 0)).up
  have v := DF.var.{u} (I := (((I ⊕ Fin 1) ⊕ Fin 1) ⊕ Fin 1) ⊕ Fin 1) (.inr 0)
  have init := (hi.eq DF.zero).and ((ha.eq DF.zero).and ((hb.eq DF.zero).and (hx.eq DF.zero)))
  have recd := (j.key r t v).mem hs.up.up.up.up
  have next := transition r t ha.up.up.up.up hb.up.up.up.up
  have out := output hs.up.up.up.up r t hx.up.up.up.up
  exact init.or ((hi.up.up.up.up.eq (j.ins j)).and (recd.and (next.and out))).ex.ex.ex.ex

theorem computation (hs : DF s) : DP (I := I) (fun W v => W.computation (s W v)) := by
  have j := (DF.var.{u} (I := I ⊕ Fin 1) (.inr 0)).up.up.up
  have r := (DF.var.{u} (I := (I ⊕ Fin 1) ⊕ Fin 1) (.inr 0)).up.up
  have t := (DF.var.{u} (I := ((I ⊕ Fin 1) ⊕ Fin 1) ⊕ Fin 1) (.inr 0)).up
  have v := DF.var.{u} (I := (((I ⊕ Fin 1) ⊕ Fin 1) ⊕ Fin 1) ⊕ Fin 1) (.inr 0)
  exact (((j.key r t v).mem hs.up.up.up.up).imp (recordStep hs.up.up.up.up j r t v)).all.all.all.all

theorem enumerates (hi : DF i) (hx : DF x) :
    DP (I := I) (fun W v => W.enumerates (i W v) (x W v)) := by
  have t := DF.var.{u} (I := I ⊕ Fin 1) (.inr 0)
  exact ((computation t).and (project t hi.up hx.up)).ex

theorem number (hi : DF i) (hx : DF x) :
    DP (I := I) (fun W v => W.number (i W v) (x W v)) := by
  have j := DF.var.{u} (I := I ⊕ Fin 1) (.inr 0)
  exact (hi.mem DF.omega).and ((enumerates hi hx).and
    ((j.mem hi.up).imp (enumerates j hx.up).neg).all)

end DP

/-- Graph on the actual natural ordinals, in the order number, object. -/
def numberFormula : language.Formula (Fin 2) :=
  (DP.number (DF.var.{u} (I := Fin 2) 0) (DF.var 1)).choose

theorem World.realize_number (W : World.{u}) (i x : W.X) :
    numberFormula.{u}.Realize ![i,x] ↔ W.number i.val x.val :=
  (DP.number (DF.var.{u} (I := Fin 2) 0) (DF.var 1)).choose_spec W ![i,x]

theorem World.syntaxNumber (W : World.{u}) {n : ℕ} (φ : language.Formula (Fin (n+1))) :
    ∃! k : W.X, numberFormula.{u}.Realize
      ![k,⟨_,W.pair (W.num n) (W.code_mem φ)⟩] := by
  let x : W.X := ⟨_,W.pair (W.num n) (W.code_mem φ)⟩
  obtain ⟨i,hi⟩ := W.number_exists x ((Numbering.num n).pair (syntaxCovered φ))
  exact ⟨i,(W.realize_number i x).mpr hi,fun j hj =>
    W.number_unique j i x ((W.realize_number j x).mp hj) hi⟩

end IU.CardinalFoundation.Relative.Internal
