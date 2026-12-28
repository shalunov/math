import IU4101SyncRows
set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace IU4101InternalCollapse
open IU4102 IU4103 IU4103.Form IU4102.Native IU4101
universe u
variable {V : Type u} [Membership V V]

/-- One fixed, internally coded completion for every short input. -/
def Padding (w a D : V) : Prop :=
  RawAddressData w a D ∧ ∀ i R k x, val D i R → val R k x →
    ((∃ j, succ j i) → void x) ∧ ((void i ∨ lim i) → ∀ n y, val x n y → void y)

theorem padding (H : ZF V) {w : V} (hw : omega w) (a : V) :
    ∃ D, Padding w a D := by
  classical
  obtain ⟨z,zw,hz⟩ := hw.1.1
  obtain ⟨m,mg,mr⟩ := constantGraph (A := el w) (B := el w) H ⟨w,fun _ => Iff.rfl⟩ (c := z) zw
  obtain ⟨r,rg,rr⟩ := constantGraph (A := el w) (B := fun t => maps t w w) H
    ⟨w,fun _ => Iff.rfl⟩ (c := m) mg
  obtain ⟨D,dg,dr⟩ := makeGraph (A := el a) (B := fun _ => True) H
    ⟨a,fun _ => Iff.rfl⟩
    (fun i f => ((∃ j, succ j i) ∧ f = m) ∨ (¬ (∃ j, succ j i) ∧ f = r))
    (ex (both (pairF 1 2 0) (alt (both (ex (succF 0 3)) (.eq 0 3))
      (both (.imp (ex (succF 0 3)) .bot) (.eq 0 4)))))
    (push m fun _ => r) (by intros; simp only [exS,andS,orS,pairS,succS,sat,push])
    (fun _ _ _ _ => trivial) (by
      intro i _
      by_cases h : ∃ j, succ j i
      · exact ⟨m,fun f => by simp only [h,true_and,not_true,false_and,or_false]⟩
      · exact ⟨r,fun f => by simp only [h,false_and,not_false_eq_true,true_and,false_or]⟩)
  have no (i : V) (v : void i ∨ lim i) : ¬ ∃ j, succ j i :=
    v.elim (fun h ⟨j,sj⟩ => h j (succMem sj)) And.right
  have plain (i f : V) (v : val D i f) (h : void i ∨ lim i) : f = r :=
    ((dr i f).mp v).2.elim (fun e => (no i h e.1).elim) And.right
  have mask (i f : V) (v : val D i f) (h : ∃ j, succ j i) : f = m :=
    ((dr i f).mp v).2.elim And.right (fun e => (e.1 h).elim)
  refine ⟨D,⟨dg,?_,?_,?_⟩,?_⟩
  · intro i f v vi
    rw [plain i f v (.inl vi)]
    apply retype rg
    intro k x kx
    rw [((rr k x).mp kx).2]
    exact retype mg fun n y ny => .inl (((mr n y).mp ny).2.symm ▸ hz)
  · intro i j f v sj
    rw [mask i f v ⟨j,sj⟩]
    exact retype mg fun k x kx => ((mr k x).mp kx).2.symm ▸
      (show sub z w from fun t h => (hz t h).elim)
  · intro i f v li
    rw [plain i f v (.inr li)]
    exact rg
  · intro i f k x v kx
    constructor
    · intro sj
      rw [mask i f v sj] at kx
      exact ((mr k x).mp kx).2.symm ▸ hz
    · intro li n y ny
      rw [plain i f v li] at kx
      rw [((rr k x).mp kx).2] at ny
      exact ((mr n y).mp ny).2.symm ▸ hz

def Padded (w a I C D : V) : Prop :=
  RawAddressData w a D ∧ (∀ i R, i ∈ I → (val D i R ↔ val C i R)) ∧
  ∀ i R k x, i ∉ I → val D i R → val R k x →
    ((∃ j, succ j i) → void x) ∧ ((void i ∨ lim i) → ∀ n y, val x n y → void y)

theorem pad_raw (H : ZF V) {w a I C : V} (hw : omega w)
    (ia : sub I a) (raw : RawAddressData w I C) :
    ∃ D, Padded w a I C D := by
  classical
  obtain ⟨E,er,zeros⟩ := padding H hw a
  obtain ⟨D,dg,dr⟩ := makeGraph (A := el a) (B := fun _ => True) H
    ⟨a,fun _ => Iff.rfl⟩ (fun i f => (i ∈ I ∧ val C i f) ∨ (i ∉ I ∧ val E i f))
    (ex (both (pairF 1 2 0) (alt (both (.mem 2 3) (valF 4 2 0))
      (both (.imp (.mem 2 3) .bot) (valF 5 2 0)))))
    (push I (push C fun _ => E)) (by intros; simp only [exS,andS,orS,pairS,valS,sat,push])
    (fun _ _ _ _ => trivial) (by
      intro i hi
      by_cases h : i ∈ I
      · obtain ⟨r,e⟩ := raw.family.2 i h
        exact ⟨r,fun f => by simpa only [h,true_and,not_true,false_and,or_false] using e f⟩
      · obtain ⟨r,e⟩ := er.family.2 i hi
        exact ⟨r,fun f => by simpa only [h,false_and,not_false_eq_true,true_and,false_or] using e f⟩)
  refine ⟨D,⟨dg,?_,?_,?_⟩,?_,?_⟩
  · intro i f v z
    exact ((dr i f).mp v).2.elim (fun e => raw.base i f e.2 z) (fun e => er.base i f e.2 z)
  · intro i j f v s
    exact ((dr i f).mp v).2.elim (fun e => raw.successor i j f e.2 s)
      (fun e => er.successor i j f e.2 s)
  · intro i f v l
    exact ((dr i f).mp v).2.elim (fun e => raw.limit i f e.2 l) (fun e => er.limit i f e.2 l)
  · intro i f hi
    exact (dr i f).trans ⟨fun h => h.2.elim And.right (fun e => (e.1 hi).elim),
      fun h => ⟨ia i hi,.inl ⟨hi,h⟩⟩⟩
  · intro i f k x hi v kx
    exact zeros i f k x (((dr i f).mp v).2.elim (fun e => (hi e.1).elim) And.right) kx

end IU4101InternalCollapse
