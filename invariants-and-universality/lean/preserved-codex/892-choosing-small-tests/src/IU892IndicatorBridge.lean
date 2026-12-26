import IU892DDiffuse
import J821Paste

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1300000
noncomputable section
namespace IU892IndicatorBridge
universe u
section
open IU.SmallTests
variable {X : Type u} [L.Structure X]

theorem formula (p : IU16410.Formula) {α : Type u} (s : Nat → α) :
    D (fun v : α → X => p.holds In (v ∘ s)) := by
  induction p generalizing α with
  | eq i j => exact D.eq (s i) (s j)
  | mem i j => exact D.atom (s i) (s j)
  | bot => exact ⟨⊥,fun _ => Iff.rfl⟩
  | imp p q hp hq => exact (hp s).imp (hq s)
  | all p ih =>
    simp only [IU16410.Formula.holds]
    apply D.all
    let t : Nat → α ⊕ Unit := IU16410.push (.inr ()) (Sum.inl ∘ s)
    have e (v : α ⊕ Unit → X) :
        IU16410.push (v (.inr ())) ((v ∘ Sum.inl) ∘ s) = v ∘ t := by
      funext i
      cases i <;> rfl
    simpa only [e] using ih t

theorem sep_schema (Z : ZF X) (p : IU16410.Formula) (s : Nat → X) (a : X) :
    ∃ b, ∀ x, x ∈ₘ b ↔ x ∈ₘ a ∧ p.holds In (IU16410.push x s) := by
  apply Z.sep
  have h := D.one (formula (X:=X) p (IU16410.push arg (param ∘ s)))
  have e (x : X) : (Sum.elim id (fun _ : Unit => x) ∘ IU16410.push arg (param ∘ s)) =
      IU16410.push x s := by funext i; cases i <;> rfl
  simpa only [e] using h

theorem repl_schema (Z : ZF X) (p : IU16410.Formula) (s : Nat → X) (a : X)
    (h : ∀ x, x ∈ₘ a → ∃ y, p.holds In (IU16410.push y (IU16410.push x s)) ∧
      ∀ z, p.holds In (IU16410.push z (IU16410.push x s)) → z = y) :
    ∃ b, ∀ y, y ∈ₘ b ↔ ∃ x, x ∈ₘ a ∧ p.holds In (IU16410.push y (IU16410.push x s)) := by
  refine Z.repl a (fun x y => p.holds In (IU16410.push y (IU16410.push x s))) ?_ h
  let t := IU16410.push sndV (IU16410.push fstV (par ∘ s))
  have d := D.two (formula (X:=X) p t)
  have e (x y : X) : (Sum.elim (Sum.elim id (fun _ : Unit => x)) (fun _ : Unit => y) ∘ t) =
      IU16410.push y (IU16410.push x s) := by
    funext i
    match i with
    | 0 | 1 | _+2 => rfl
  simpa only [e] using d

/-- The input set of graph tapes can be sent to a single internal set of
subsets of omega.  The readback is pointwise on every original graph. -/
theorem tape_image (Z : ZF X) {c w A : X} (hc : CantorSpace c w) (ha : Sub A c) :
    ∃ o T, One o ∧ (∀ t, t ∈ₘ T → Sub t w) ∧
      ∀ x, x ∈ₘ c → ∃ t, (∀ i, i ∈ₘ t ↔ Get x i o) ∧ (t ∈ₘ T ↔ x ∈ₘ A) := by
  obtain ⟨b,⟨z,o,hz,ho,hb⟩,hpow⟩ := hc
  obtain ⟨pw,hpw⟩ := Z.power w
  obtain ⟨T,hT⟩ := Z.cut pw (fun e => ∃ y, y ∈ₘ e (param A) ∧
    ∀ i, i ∈ₘ e arg ↔ Get y i (e (param o))) (by
      apply D.ex; apply D.conj
      · apply D.atom
      apply D.all; apply D.iff
      · apply D.atom
      apply D.Get)
  change ∀ t, t ∈ₘ T ↔ t ∈ₘ pw ∧ ∃ y, y ∈ₘ A ∧ ∀ i, i ∈ₘ t ↔ Get y i o at hT
  refine ⟨o,T,⟨z,hz,ho⟩,fun t h => (hpw t).mp ((hT t).mp h).1,fun x hx => ?_⟩
  have fx := (hpow x).mp hx
  obtain ⟨t,ht⟩ := Z.cut w (fun e => Get (e (param x)) (e arg) (e (param o))) (by apply D.Get)
  change ∀ i, i ∈ₘ t ↔ i ∈ₘ w ∧ Get x i o at ht
  have r (i : X) : i ∈ₘ t ↔ Get x i o :=
    (ht i).trans ⟨And.right,fun h => ⟨fx.1.domain h,h⟩⟩
  refine ⟨t,r,?_,fun h => (hT t).mpr ⟨(hpw t).mpr (fun i hi => ((ht i).mp hi).1),x,h,r⟩⟩
  intro h
  obtain ⟨_,y,hy,ry⟩ := (hT t).mp h
  have fy := (hpow y).mp (ha y hy)
  have casesB (a : X) (e : a ∈ₘ b) : a = z ∨ a = o := by
    rcases (hb a).mp e with g|g
    · exact .inl (((ho a).mp g).resolve_left (hz a))
    · exact .inr g
  have eq : x = y := by
    apply Z.mapExt fx.1 fy.1
    intro i _ a d ga gd
    rcases casesB a (fx.range ga) with rfl'|g
    · rcases casesB d (fy.range gd) with f|f
      · exact rfl'.trans f.symm
      · subst d
        exact fx.single ga ((r i).mp ((ry i).mpr gd))
    · subst a
      exact fy.single ((ry i).mp ((r i).mpr ga)) gd
  exact eq.symm ▸ hy

#check DMeasure.failure_diffuse
end

open IU823FO IU821FO
variable {M : Model.{u}}

def Flag (A : M.obj) (x y : IU823FO.Real M) : Prop :=
  ∀ i : N M, bit y i = 1 ↔ i = 0 ∧ M.mem x.v A

theorem indicator (M : Model.{u}) (A : M.obj) :
    ∃ R : M.obj, Typed M R ∧ Total M R ∧
      ∀ x y : IU823FO.Real M, Rel R x y ↔ Flag A x y := by
  let P := fun z => ∃ x y : IU823FO.Real M, z = M.ordered x.v y.v ∧ Flag A x y
  have d : D (base M) P := by unfold P Flag; jl
  obtain ⟨R,r⟩ := sep (M.power (M.power (M.power M.omega))) d
  have exactR (x y : IU823FO.Real M) : Rel R x y ↔ Flag A x y := by
    rw [IU821FO.Rel,r]
    constructor
    · rintro ⟨_,a,b,e,h⟩
      obtain ⟨u,v⟩ := op_inj (M:=M) e
      rwa [IU823FO.Real.ext u,IU823FO.Real.ext v]
    · exact fun h => ⟨pair_bound ((M.power_spec _ _).mpr x.sub)
        ((M.power_spec _ _).mpr y.sub),x,y,rfl,h⟩
  refine ⟨R,?_,?_,exactR⟩
  · intro z hz
    obtain ⟨_,x,y,h,_⟩ := (r z).mp hz
    exact ⟨x,y,h⟩
  · intro x
    have t : D (base M) (fun z => z = M.empty ∧ M.mem x.v A) := by jl
    obtain ⟨b,hb⟩ := sep M.omega t
    refine ⟨⟨b,fun z hz => ((hb z).mp hz).1⟩,(exactR _ _).mpr (fun i => ?_)⟩
    rw [bit_one]
    change M.mem i.v b ↔ _
    rw [hb,and_iff_right i.ok]
    exact and_congr ⟨fun h => N.ext h,fun e => congrArg N.v e⟩ Iff.rfl

theorem coded_indicator (M : Model.{u}) (ad : AD M) (A : M.obj) :
    ∃ R G : M.obj, ∃ C E : IU823FO.Real M, Typed M R ∧ Total M R ∧
      (∀ x y : IU823FO.Real M, Rel R x y ↔ Flag A x y) ∧
      IU821FO.Borel G C ∧ Small E ∧
      (∀ x y, ¬ AllOpen E x → Rel G x y → Rel R x y) ∧
      ∀ x : IU823FO.Real M, ¬ AllOpen E x →
        (M.mem x.v A ↔ ∃ j, ∀ k, OpenAt C (cp 0 (cp j k)) x) := by
  obtain ⟨R,t,u,f⟩ := indicator M A
  obtain ⟨G,C,E,b,h,g⟩ := printed_local_selection_measure_821 M ad R t u
  refine ⟨R,G,C,E,t,u,f,b,h,g,fun x hx => ?_⟩
  obtain ⟨y,hy⟩ := b.2.1 x
  have e := (f x y).mp (g x y hx hy) 0
  rw [and_iff_right rfl] at e
  exact e.symm.trans ((read_rel b.1).mp hy 0)

theorem unique_flag {A : M.obj} {x y z : IU823FO.Real M} (hy : Flag A x y) (hz : Flag A x z) : y = z :=
  ext_one fun i => (hy i).trans (hz i).symm

theorem other_bits {A : M.obj} {x y : IU823FO.Real M} (hy : Flag A x y) {i : N M} (h : i ≠ 0) :
    bit y i = 0 := by
  have e : ¬ M.mem i.v y.v := fun m => h (((hy i).mp (bit_one.mpr m)).1)
  exact ite_eq_right e

#print axioms unique_flag
#print axioms other_bits
#check coded_indicator
#print axioms coded_indicator
#print axioms sep_schema
#print axioms repl_schema
#print axioms tape_image

theorem read_sets (C E : IU823FO.Real M) :
    ∃ B U : M.obj, ∀ x : IU823FO.Real M,
      (M.mem x.v B ↔ ∃ j, ∀ k, OpenAt C (cp 0 (cp j k)) x) ∧
      (M.mem x.v U ↔ AllOpen E x) := by
  have d : D (base M) (fun z => ∃ j, ∀ k, OpenAt C (cp 0 (cp j k)) (view M z)) := by jl
  have e : D (base M) (fun z => AllOpen E (view M z)) := by jl
  obtain ⟨B,h⟩ := sep (M.power M.omega) d
  obtain ⟨U,g⟩ := sep (M.power M.omega) e
  refine ⟨B,U,fun x => ?_⟩
  have hx := (M.power_spec M.omega x.v).mpr x.sub
  simp only [h,g,hx,view_eq,true_and]

#print axioms read_sets
#print axioms formula
#print axioms indicator
#check tape_image
end IU892IndicatorBridge
