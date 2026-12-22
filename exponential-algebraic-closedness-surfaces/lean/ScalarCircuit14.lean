module
public import TowerExtension14
@[expose] public section
noncomputable section
open Set Function Polynomial
namespace EAC.ResultI.Count.HP.Local.Real14.Pfaff
inductive RingOp | add | sub | mul
def RingOp.apply {R : Type} [CommRing R] : RingOp→R→R→R
  | .add,x,y => x+y | .sub,x,y => x-y | .mul,x,y => x*y

/-- Finite division-free exp/arctan circuits. Arguments of both primitives may
themselves contain arbitrary alternations of BOTH primitives. -/
inductive Circuit (β : Type)
  | var : β→Circuit β
  | bin : RingOp→Circuit β→Circuit β→Circuit β
  | unary : Bool→Circuit β→Circuit β

namespace Circuit
variable {β S A:Type} [CommRing A]
def eval : Circuit β→(β→ℝ)→ℝ
  | .var j,v => v j
  | .bin o c d,v => o.apply (c.eval v) (d.eval v)
  | .unary e c,v => value e (c.eval v)

def Lift (T : Tower S A) (f : S→ℝ→ℝ) : Prop :=
  ∃(B : Type) (_ : CommRing B) (U : Tower S B) (η : A→+*B) (z : B),
    (∀x t a,U.ev x t (η a)=T.ev x t a) ∧ (∀x t,U.ev x t z=f x t)

/-- Flatten both branches into a single common tower, retaining every old
coordinate and its interpretation. Not a per-parameter choice of syntax. -/
theorem compile (c : Circuit β) (T : Tower S A) (v : β→A) :
    Lift T (fun x t => c.eval (fun j => T.ev x t (v j))) := by
  induction c generalizing A with
  | var j => exact ⟨A,inferInstance,T,RingHom.id A,v j,fun _ _ _=>rfl,fun _ _=>rfl⟩
  | bin o c d hc hd =>
    obtain ⟨B,_,U,i,y,hi,hy⟩ := hc T v
    obtain ⟨C,_,V,j,z,hj,hz⟩ := hd U (i∘v)
    refine ⟨C,inferInstance,V,j.comp i,o.apply (j y) z,fun x t a => (hj x t _).trans (hi x t a),?_⟩
    intro x t
    have hh : (fun j => U.ev x t ((i∘v) j)) = (fun j => T.ev x t (v j)) := funext (fun j => hi x t _)
    cases o <;> simp only [RingOp.apply,eval,map_add,map_sub,map_mul,hj,hy,hz,hh]
  | unary e c ih =>
    obtain ⟨B,_,U,i,y,hi,hy⟩ := ih T v
    let V := U.extend e y
    refine ⟨B[X],inferInstance,V,Polynomial.C.comp i,X,?_,?_⟩
    · intro x t a; simpa [V,Tower.extend,Tower.extendEv] using hi x t a
    intro x t
    change U.extendEv e y x t X=value e _
    simp only [Tower.extendEv,coe_eval₂RingHom,eval₂_X,Tower.Y,Tower.v,hy]

abbrev Code (S : Type) := Circuit (Option (S→ℝ))
def run (f : Code S) (x : S) (t : ℝ) := f.eval (Option.elim' t (fun a => a x))

theorem present (f : Code S) : Lift (Tower.base S) f.run := by
  let v : Option (S→ℝ)→Polynomial (S→ℝ) := Option.elim' X (fun g=>C g)
  have h := f.compile (Tower.base S) v
  have eq (x : S) (t : ℝ) : (fun j => (Tower.base S).ev x t (v j)) = Option.elim' t (fun a => a x) := by
    funext j;cases j <;> simp [v,Tower.base,ScalarCode.coeffMap]
  change Lift _ (fun x t => f.eval (Option.elim' t (fun a => a x)))
  simpa only [eq] using h

theorem analytic (f : Code S) (x : S) : AnalyticOnNhd ℝ (f.run x) univ := by
  obtain ⟨_,_,T,_,z,_,hz⟩ := f.present
  simpa only [hz] using T.analytic z x

/-- Uniform finiteness for all fixed arbitrary-depth scalar formula formats
with +, -, ×, exp, atan, real parameters and the one free input. -/
theorem uniform (f : Code S) : ∃K,∀x,(∃t,f.run x t≠0)→Size (fun t => f.run x t=0) K := by
  obtain ⟨_,_,T,_,z,_,hz⟩ := f.present
  simpa only [hz] using T.uniform z

theorem sign_cells {I : Type} [Fintype I] (f : I→Code S) (accept : (I→ℤ)→Prop) :
    ∃K,∀x,interior {t | accept (fun i => sgn ((f i).run x t))}=∅ →
      Size (fun t => accept (fun i => sgn ((f i).run x t))) K := by
  choose k hk using fun i => (f i).uniform
  obtain ⟨B,hB⟩ := Finite.bddAbove_range k
  refine ⟨Fintype.card I*B,fun x empty => ?_⟩
  apply signs_size (fun i => (f i).run x) (fun i => continuousOn_univ.mp ((f i).analytic x).continuousOn) B _ accept empty
  exact fun i nz => (hk i x nz).mono (hB (mem_range_self i))
end Circuit
end EAC.ResultI.Count.HP.Local.Real14.Pfaff
end
