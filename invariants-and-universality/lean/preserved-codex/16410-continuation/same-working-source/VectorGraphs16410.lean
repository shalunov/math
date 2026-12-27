import ModelVector16410
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU16410
open ZFCModel Modulus
universe u
variable {M : ZFCModel.{u}} {P : Modulus M} {A : M.obj} {X : Type u} {C : M.Ctx X}
  {f g : X → Vec P A} {i : X → M.obj}

def DV (C : M.Ctx X) (f : X → Vec P A) := DF C (fun x => (f x).code)
theorem DV.code (d : DV C f) : DF C (fun x => (f x).code) := d
theorem DV.up (d : DV C f) : DV (bindC C) (fun x => f x.1) := d.code.up
theorem DV.const (C : M.Ctx X) (v : Vec P A) : DV C (fun _ => v) := DF.const _ _
theorem DV.eval (a : DV C f) (b : DF C i) : DR C (fun x => (f x).atI (i x)) :=
  DR.read (a.code.ev b)
theorem DV.read (a : DF C i) : DV C (fun x => Vec.read P A (i x)) := by
  apply DF.graph
  have h : DP (bindC C) (fun x => (M.Map (i x.1) A P.p.val ∧ x.2=i x.1) ∨
      (¬M.Map (i x.1) A P.p.val ∧ x.2=(0 : Vec P A).code)) := by
    have a' := a.up
    res16410
  apply h.congr
  intro x
  unfold Vec.read
  dsimp only
  split
  · rename_i h; simp only [h,true_and,not_true_eq_false,false_and,or_false]
  · rename_i h; simp only [h,false_and,not_false_eq_true,true_and,false_or]

theorem DV.eq (a : DV C f) (b : DV C g) : DP C (fun x => f x=g x) :=
  (DP.eq a.code b.code).congr fun _ => ⟨Vec.eq,congrArg Vec.code⟩
theorem DV.all {Q : X → Vec P A → Prop}
    (a : DP (bindC C) (fun x => Q x.1 (Vec.read P A x.2))) :
    DP C (fun x => ∀ n, Q x n) :=
  (DP.every (R := fun x y => Q x (Vec.read P A y)) a).congr fun _ =>
    ⟨fun g n => Vec.read_code n ▸ g n.code,fun g _ => g _⟩
theorem DV.ex {Q : X → Vec P A → Prop}
    (a : DP (bindC C) (fun x => Q x.1 (Vec.read P A x.2))) :
    DP C (fun x => ∃ n, Q x n) :=
  (DP.some (R := fun x y => Q x (Vec.read P A y)) a).congr fun _ =>
    ⟨fun ⟨_,e⟩ => ⟨_,e⟩,fun ⟨n,e⟩ => ⟨n.code,(Vec.read_code n).symm ▸ e⟩⟩

theorem DV.fn {F : X → M.obj → P.R}
    (d : DR (bindC (bindC C)) (fun x => F x.1.1 x.2))
    (e : ∀ x j, M.mem j A → (f x).atI j = F x j) : DV C f := by
  apply DF.graph
  have h : DP (bindC C) (fun x => M.Map x.2 A P.p.val ∧
      ∀ j, M.mem j A → P.read (M.ev x.2 j)=F x.1 j) := by
    apply DP.both
    · res16410
    apply DP.every
    apply DP.imp
    · res16410
    exact DR.eq (DR.read (DF.ev (DF.here _).up (DF.here _))) d
  apply h.congr
  intro x
  constructor
  · rintro ⟨m,g⟩
    exact congrArg Vec.code (Vec.ext (v := Vec.mk (P := P) x.2 m) (w := f x.1)
      (fun j hj => (g _ hj).trans (e _ _ hj).symm))
  · intro a
    change x.2=(f x.1).code at a
    rw [a]
    exact ⟨(f x.1).map,e x.1⟩

theorem DV.add (a : DV C f) (b : DV C g) : DV C (fun x => f x+g x) :=
  DV.fn (F := fun x j => (f x).atI j + (g x).atI j)
    ((a.up.up.eval (DF.here _)).add (b.up.up.eval (DF.here _))) (fun _ _ h => Vec.add_at _ _ h)
theorem DV.neg (a : DV C f) : DV C (fun x => -f x) :=
  DV.fn (F := fun x j => -(f x).atI j) ((a.up.up.eval (DF.here _)).neg)
    (fun _ _ h => Vec.neg_at _ h)
theorem DV.scale {n : X → M.N} (a : DN C n) (b : DV C f) :
    DV C (fun x => Vec.scale (n x) (f x)) :=
  DV.fn (F := fun x j => times (n x) ((f x).atI j))
    (DR.times a.up.up (b.up.up.eval (DF.here _))) (fun _ _ h => Vec.scale_at _ _ h)
macro "vec16410" : tactic => `(tactic|
  with_reducible repeat first | apply DV.code
                              | apply DV.const
                              | apply DV.read
                              | apply DV.add
                              | apply DV.scale
                              | apply DV.eval
                              | apply DV.eq
                              | apply DV.neg
                              | apply DV.all
                              | apply DV.ex
                              | apply DR.nat
                              | apply DR.const
                              | apply DR.red
                              | apply DR.read
                              | apply DR.add
                              | apply DR.times
                              | apply DR.eq
                              | apply DR.neg
                              | apply DR.all
                              | apply DR.ex
                              | apply DF.ev
                              | apply DP.sub
                              | apply DP.inj
                              | assumption
                              | apply DP.eqN
                              | apply DP.ltN
                              | apply DP.leN
                              | apply DP.allN
                              | apply DP.exN
                              | apply DN.const
                              | apply DN.read
                              | apply DN.next
                              | apply DN.up
                              | apply DF.valN
                              | apply DP.mem
                              | apply DP.eq
                              | apply DP.atPair
                              | apply DP.equi
                              | apply DP.graph
                              | apply DP.product
                              | apply DP.both
                              | apply DP.either
                              | apply DP.iff
                              | apply DP.neg
                              | apply DP.imp
                              | apply DP.some
                              | apply DP.every
                              | apply DF.here
                              | apply DF.input
                              | apply DF.const
                              | apply DF.up
                              | apply DF.ordered
                              | apply DF.pair
                              | apply DF.succ
                              | apply DN.add
                              | apply DN.mul
                              | apply DF.here1
                              | apply DF.input1
                              | apply DF.here2
                              | apply DF.input2
                              | apply DF.here3
                              | apply DF.input3
                              | apply DF.here4
                              | apply DF.input4
                              | apply DF.here5
                              | apply DF.input5
                              | apply DF.here6
                              | apply DF.input6
                              | apply DF.here7
                              | apply DF.input7
                              | apply DF.here8
                              | apply DF.input8
                              | apply DF.here9
                              | apply DF.input9)
end IU16410
