import IU611MartinLocal

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2500000
set_option maxRecDepth 4096
open IU16410
noncomputable section
namespace IU611.Martin
universe u
open IU611.L
variable {M : Sets.{u}} [z : ZF M] {α : Type u} {E : Context M α}
variable {a b c d e f g h i j k l m n p q r s t v w x y B : M.obj}

/- Every lower tape can be recovered from four tapes of the same
degree by two differences and one union. This bypasses any assumption
of cross-model absoluteness of a computation or of a finite program. -/

open IU823FO
variable {u : M.obj}

theorem bitMem (x : Tape M) (j : Num M) : M.mem j.v x.v ↔ bit x j ≠ 0 := by
  unfold bit
  by_cases e : (machine M).mem j.v x.v
  · rw [ite_eq_left e]
    exact iff_of_true e nz
  rw [ite_eq_right e]
  exact iff_of_false e (fun k => k rfl)

theorem fourTapes {x r : Tape M} (h : TLe x r) :
    ∃ a b c d : Tape M, degree a = degree r ∧ degree b = degree r ∧ degree c = degree r ∧
      degree d = degree r ∧ ∀ j : Num M, M.mem j.v x.v ↔
        (M.mem j.v a.v ∧ ¬ M.mem j.v b.v) ∨ (M.mem j.v c.v ∧ ¬ M.mem j.v d.v) := by
  let v := Computes.ident (o:=bit r)
  have he := Computes.ap h (v.add v)
  have ho := Computes.ap h (v.add v).succ
  have z0 := Computes.kon (o:=bit r) 0
  let e := tape (fun i => bit x (ev i))
  let o := tape (fun i => bit x (S (ev i)))
  let b : Tape M := tape (fun _ => 0)
  have le : TLe e r := he.bool.cong fun i => (he.1.bit_tape i).symm
  have lo : TLe o r := ho.bool.cong fun i => (ho.1.bit_tape i).symm
  have lb : TLe b r := z0.bool.cong fun i => (z0.1.bit_tape i).symm
  have l (s : Tape M) (k : TLe s r) : degree (join s r) = degree r :=
    (degree_eq ..).mpr ⟨join_le k (TLe.refl _),join_r ..⟩
  have m (s : Tape M) (k : TLe s r) : degree (join r s) = degree r :=
    (degree_eq ..).mpr ⟨join_le (TLe.refl _) k,join_l ..⟩
  refine ⟨_,_,_,_,l _ le,l _ lb,m _ lo,m _ lb,fun i => ?_⟩
  have even (i : Num M) : bit e i = bit x (ev i) :=
    (he.1.bit_tape i).trans (bit_bool x _)
  have odd (i : Num M) : bit o i = bit x (S (ev i)) :=
    (ho.1.bit_tape i).trans (bit_bool x _)
  have zero (i : Num M) : bit b i = 0 := (z0.1.bit_tape i).trans b0
  simp only [bitMem]
  rcases parity i with ⟨j,rfl|rfl⟩
  · rw [ev,(join_spec e r j).1,(join_spec b r j).1,(join_spec r o j).1,
      (join_spec r b j).1,even,zero]
    exact ⟨fun h => .inl ⟨h,fun n => n rfl⟩,fun k => k.elim And.left (fun v => (v.2 v.1).elim)⟩
  rw [ev,(join_spec e r j).2,(join_spec b r j).2,(join_spec r o j).2,
    (join_spec r b j).2,odd,zero]
  exact ⟨fun h => .inr ⟨h,fun n => n rfl⟩,fun k => k.elim (fun v => (v.2 v.1).elim) And.left⟩

theorem lowerTape {x r : Tape M} (h : TLe x r) (s : Seed M u (degree r) t) :
    Inner M t x.v := by
  let j := inc s.2.1
  let N := model s.2.1
  haveI : ZF N := modelZF _
  obtain ⟨a,b,c,d,ha,hb,hc,hd,p⟩ := fourTapes h
  have inDeg (v : Tape M) (k : degree v = degree r) : Inner M t v.v := by
    apply s.degree.down s.2.1
    rw [← k]
    exact (degree_spec v _).mpr ⟨_,rfl,TLe.refl _,TLe.refl _⟩
  let A : N.obj := ⟨_,inDeg a ha⟩
  let B : N.obj := ⟨_,inDeg b hb⟩
  let C : N.obj := ⟨_,inDeg c hc⟩
  let D' : N.obj := ⟨_,inDeg d hd⟩
  obtain ⟨y,k⟩ := separate N.omega (P:=fun i =>
    (N.mem i A ∧ ¬ N.mem i B) ∨ (N.mem i C ∧ ¬ N.mem i D')) (by repeat' foStep)
  have g : j.up y = x.v := by
    apply z.ext
    intro i
    constructor
    · intro l
      obtain ⟨i,hi,rfl⟩ := (j.members ..).mp l
      obtain ⟨n,w⟩ := (k _).mp hi
      exact (p ⟨j.up i,n⟩).mpr w
    intro l
    let i' : N.obj := ⟨_,innerOrdinal s.2.1 (natOrdinal (x.sub _ l))⟩
    exact j.mem.mpr ((k i').mpr ⟨x.sub _ l,(p ⟨i,x.sub _ l⟩).mp l⟩)
  exact g ▸ (show Inner M t (j.up y) from y.property)

end IU611.Martin
