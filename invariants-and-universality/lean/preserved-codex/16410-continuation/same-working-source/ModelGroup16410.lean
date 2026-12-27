import RadiusArithmetic16410
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU16410
open ZFCModel
universe u
variable {M : ZFCModel.{u}} {X : Type u} {C : M.Ctx X}

structure Point (G : GroupCode M) where
  v : M.obj
  mem : M.mem v G.carrier

namespace Point
variable {G : GroupCode M}
theorem ext {x y : Point G} (p : x.v = y.v) : x=y := by
  cases x; cases y; cases p; rfl

instance : One (Point G) := ⟨⟨G.id,G.unit_mem⟩⟩
instance : Inv (Point G) := ⟨fun x => ⟨G.inverse x.v,(G.unary.2 _ x.mem).1⟩⟩
theorem pm (x y : Point G) : M.mem (G.prod x.v y.v) G.carrier := by
  obtain ⟨D,h,e⟩ := G.binary
  exact (e.2 _ ((h _).mpr ⟨_,_,x.mem,y.mem,rfl⟩)).1
instance : Mul (Point G) := ⟨fun x y => ⟨_,pm x y⟩⟩
instance : Group (Point G) where
  mul_assoc a b c := ext (G.assoc _ _ _ a.mem b.mem c.mem)
  one_mul a := ext (G.unit_law _ a.mem).1
  mul_one a := ext (G.unit_law _ a.mem).2
  inv_mul_cancel a := ext (G.inv_law _ a.mem).1

def read (G : GroupCode M) (x : M.obj) : Point G := by
  classical
  exact if h : M.mem x G.carrier then ⟨x,h⟩ else 1

@[simp] theorem read_v (x : Point G) : read G x.v = x := by
  apply ext; unfold read; rw [dite_eq_left x.mem]

def inside (x : Point G) (U : M.obj) := M.mem x.v U
theorem fit {U : M.obj} (h : M.sub U G.carrier) (z : M.obj) :
    M.mem z U ↔ M.mem z G.carrier ∧ (read G z).inside U := by
  have e (hz : M.mem z G.carrier) : read G z = ⟨z,hz⟩ := read_v ⟨z,hz⟩
  exact ⟨fun u => ⟨h _ u,(e (h _ u)).symm ▸ (show (Point.mk z (h _ u)).inside U from u)⟩,
    fun ⟨m,w⟩ => by rw [e m] at w; exact w⟩

end Point
variable {G : GroupCode M} {f g : X → Point G}
def DG (C : M.Ctx X) (f : X → Point G) := DF C (fun x => (f x).v)
theorem DG.const (C : M.Ctx X) (a : Point G) : DG C (fun _ => a) := DF.const _ _
theorem DG.up (a : DG C f) : DG (bindC C) (fun x => f x.1) := DF.up a
theorem DG.inv (a : DG C f) : DG C (fun x => (f x)⁻¹) :=
  DF.image a G.unary (fun x => (f x).mem)
theorem DG.mul (a : DG C f) (b : DG C g) : DG C (fun x => f x * g x) := by
  obtain ⟨D,h,e⟩ := G.binary
  exact DF.image (DF.ordered a b) e (fun x => (h _).mpr ⟨_,_,(f x).mem,(g x).mem,rfl⟩)
theorem DG.val (a : DG C f) : DF C (fun x => (f x).v) := a
theorem DG.read {t : X → M.obj} (a : DF C t) : DG C (fun x => Point.read G (t x)) := by
  apply DF.graph
  have h : DP (bindC C) (fun x => (M.mem (t x.1) G.carrier ∧ x.2 = t x.1) ∨
      (¬M.mem (t x.1) G.carrier ∧ x.2 = G.id)) := by df16410
  apply h.congr
  intro x
  unfold Point.read
  dsimp only
  split
  · rename_i h; simp only [h,true_and,not_true_eq_false,false_and,or_false]
  · rename_i h; simp only [h,false_and,not_false_eq_true,true_and,false_or]; rfl
theorem DP.inG {t : X → M.obj} (a : DG C f) (b : DF C t) :
    DP C (fun x => (f x).inside (t x)) := DP.mem a b
theorem DP.eqG (a : DG C f) (b : DG C g) : DP C (fun x => f x = g x) :=
  (DP.eq (DG.val a) (DG.val b)).congr fun _ => ⟨Point.ext,congrArg Point.v⟩
theorem DP.allG {R : X → Point G → Prop}
    (h : DP (bindC C) (fun x => R x.1 (Point.read G x.2))) : DP C (fun x => ∀ n, R x n) :=
  (DP.every (R := fun x y => R x (Point.read G y)) h).congr fun _ =>
    ⟨fun g n => Point.read_v n ▸ g n.v,fun g _ => g _⟩
theorem DP.exG {R : X → Point G → Prop}
    (h : DP (bindC C) (fun x => R x.1 (Point.read G x.2))) : DP C (fun x => ∃ n, R x n) :=
  (DP.some (R := fun x y => R x (Point.read G y)) h).congr fun _ =>
    ⟨fun ⟨_,e⟩ => ⟨_,e⟩,fun ⟨n,e⟩ => ⟨n.v,(Point.read_v n).symm ▸ e⟩⟩
macro "gp16410" : tactic => `(tactic|
  with_reducible repeat first | apply DP.allG
                              | apply DP.exG
                              | apply DP.inG
                              | apply DP.eqG
                              | apply DG.val
                              | apply DG.const
                              | apply DG.read
                              | apply DG.inv
                              | apply DG.mul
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
