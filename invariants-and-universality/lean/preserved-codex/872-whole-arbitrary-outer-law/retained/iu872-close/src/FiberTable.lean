import Fiber
import SwapFactor

/-!
The two outer tests for a fixed recorded table. Both have codes on the
entire outer set, including parameters outside the mass-one incidence
event. Factor graphs must work at every parameter with a pattern.
-/
namespace IU872.ZF
universe u
variable {V : Type u}

namespace Ops.Model.ArrayData
variable {M : Ops V} {h : M.Model} {I D q a K f j s v L C G : V}
variable (A : h.ArrayData D q I a)
set_option maxHeartbeats 6000000

/-- A full test of the degree tuple has an actual law member as its code. -/
private theorem fiber_mass_code (p : V → Prop) (fo : M.FO p) :
    A.Prob (fun x => p x.val) ↔
      ∃ Z, M.E Z A.law ∧ ∀ x, M.E x Z ↔ M.E x (h.space I D) ∧ p x :=
  (A.exact_mass (h.intro_test _ p fo (fun _ => Iff.rfl))).trans
    (mass_test (p := p) (fun _ => Iff.rfl))

private theorem price_code (h : M.Model) (I : V) :
    ∃ r, ∀ k O, M.E k M.N →
      (M.App r k O ↔ M.CostCover I (h.space I h.tape) k O) := by
  let X := h.space I h.tape
  obtain ⟨r,_,er⟩ := h.graph M.N (M.pow X) (M.CostCover I X) (M.cost_fo I X)
  refine ⟨r,?_⟩
  intro k O hk
  exact ⟨fun c => ((er _ _).mp c).2.2,fun c => (er _ _).mpr ⟨hk,h.pow.mpr c.1.1,c⟩⟩

/-- Code the nested fresh-row test on all parameter and output pairs. -/
private theorem resample_table (S J K f : V) :
    ∃ r, ∀ s j, M.E s S → M.E j J → (M.App r s j ↔ A.Resample K f s j) := by
  let N := M.succ M.zero
  let X := h.space I h.tape
  let Y := h.space N h.tape
  obtain ⟨a,ea⟩ := price_code h I
  obtain ⟨b,eb⟩ := price_code h N
  let P := fun s j => ∀ i, M.E i I →
    ∀ k, M.E k M.N → ∃ O, M.App a k O ∧ ∀ x, M.E x X →
    (∀ l, M.E l M.N → ∃ U, M.App b l U ∧ ∀ y, M.E y Y →
      (∃ t w, M.App y M.zero t ∧ M.E w X ∧ M.Agrees i x t w ∧
        (M.App K i j ↔ M.Changes A.draw f s x w j)) ∨ M.E y U) ∨ M.E x O
  have fo : M.FO (fun t : V × V => P t.1 t.2) := by
    unfold P Agrees Changes Output
    zf_form
  obtain ⟨r,_,er⟩ := h.graph S J P fo
  refine ⟨r,?_⟩
  intro s j hs hj
  constructor
  · intro a' i hi k hk
    obtain ⟨O,co,hit⟩ := ((er _ _).mp a').2.2 _ hi _ hk
    refine ⟨O,(ea _ _ hk).mp co,fun x => (hit _ x.property).imp_left ?_⟩
    intro good l hl
    obtain ⟨U,cu,ok⟩ := good _ hl
    refine ⟨U,(eb _ _ hl).mp cu,fun y => (ok _ y.property).imp_left ?_⟩
    rintro ⟨t,w,e,hw,g,c⟩
    exact ⟨t,w,e,h.space_iff.mp hw,g,c⟩
  · intro full
    refine (er _ _).mpr ⟨hs,hj,?_⟩
    intro i hi k hk
    obtain ⟨O,co,hit⟩ := full _ hi _ hk
    refine ⟨O,(ea _ _ hk).mpr co,fun x hx => (hit ⟨x,hx⟩).imp_left ?_⟩
    intro good l hl
    obtain ⟨U,cu,ok⟩ := good _ hl
    refine ⟨U,(eb _ _ hl).mpr cu,fun y hy => (ok ⟨y,hy⟩).imp_left ?_⟩
    rintro ⟨t,w,e,fw,g,c⟩
    exact ⟨t,w,e,h.space_iff.mpr fw,g,c⟩

/-- One code for the conjunction of all three pattern clauses across J. -/
theorem patterns_internal (S J L K f : V) :
    M.Internal S (fun s => ∀ j : M.El J, A.Pattern L K f s.val j.val) := by
  obtain ⟨r,er⟩ := A.resample_table S J K f
  let X := h.space I D
  let inc := fun s j x => ∀ i, M.E i I →
    (M.App K i j ↔ M.ComputesAt L f (M.op s x) i j)
  let P := fun s j =>
    (∃ Z, M.E Z A.law ∧ ∀ x, M.E x Z ↔ M.E x X ∧ inc s j x) ∧
    M.App r s j ∧
    ((¬ ∃ i, M.App K i j) → ∃ v, M.E v D ∧
      ∃ Z, M.E Z A.law ∧ ∀ x, M.E x Z ↔ M.E x X ∧ M.Output f s x j v)
  have eq (s : M.El S) (j : M.El J) : P s.val j.val ↔ A.Pattern L K f s.val j.val := by
    unfold P Pattern
    refine and_congr ?_ (and_congr (er _ _ s.property j.property) ?_)
    · refine (A.fiber_mass_code (inc s.val j.val) (by unfold inc ComputesAt; zf_form)).symm.trans ?_
      have eq : (fun x : M.El X => inc s.val j.val x.val) =
          (fun x => ∀ i : M.El I, M.App K i.val j.val ↔
            M.ComputesAt L f (M.op s.val x.val) i.val j.val) := by
        apply funext
        intro x
        exact propext ⟨fun p i => p _ i.property,fun p i hi => p ⟨i,hi⟩⟩
      exact Iff.of_eq (congrArg A.Prob eq)
    · exact imp_congr Iff.rfl (exists_congr fun v => and_congr Iff.rfl
        (A.fiber_mass_code (fun x => M.Output f s.val x j.val v) (by unfold Output; zf_form)).symm)
  refine h.intro_test _ (fun s => ∀ j, M.E j J → P s j)
    (by unfold P inc ComputesAt Output; zf_form) ?_
  intro s
  exact ⟨fun p j => (eq s j).mp (p _ j.property),fun p j hj => (eq s ⟨j,hj⟩).mpr (p ⟨j,hj⟩)⟩

/-- A successful graph at one parameter, encoded with variable C.
The parameter space and the graph domain are sets quantified in the formula. -/
private def Works (S f s j C : V) :=
  ∃ X Y G, (∀ x, M.E x X ↔ M.IsFun x C D) ∧ M.Cross S X Y ∧ M.IsFun G Y D ∧
    ∃ Z, M.E Z A.law ∧ ∀ d, M.E d Z ↔ M.E d (h.space I D) ∧
      ∃ u v, M.E u X ∧ M.Restriction d C u ∧ M.App G (M.op s u) v ∧ M.Output f s d j v

private theorem works_iff {S : V} :
    A.Works S f s j C ↔
      ∃ G, M.IsFun G (h.prod S (h.space C D)) D ∧
        A.Prob (FiberTest (h := h) (I := I) (D := D) f s j C G) := by
  let Q := fun G d => ∃ u v, M.E u (h.space C D) ∧ M.Restriction d C u ∧
    M.App G (M.op s u) v ∧ M.Output f s d j v
  have test (G) := A.fiber_mass_code (Q G) (by unfold Q Restriction Output; zf_form)
  have eq (G) : (fun d : M.El (h.space I D) => Q G d.val) =
      FiberTest (h := h) (I := I) (D := D) f s j C G :=
    funext fun _ => propext (exists_congr fun _ => exists_congr fun _ =>
      and_congr h.space_iff Iff.rfl)
  constructor
  · rintro ⟨X,Y,G,ex,ey,fg,full⟩
    have eqX : X = h.space C D := h.ext fun x => (ex x).trans h.space_iff.symm
    subst X
    have eqY : Y = h.prod S (h.space C D) := h.ext fun t => (ey t).trans h.prod_iff.symm
    subst Y
    exact ⟨G,fg,eq G ▸ (test G).mpr full⟩
  · rintro ⟨G,fg,full⟩
    refine ⟨_,_,G,fun _ => h.space_iff,fun _ => h.prod_iff,fg,(test G).mp ?_⟩
    rw [eq G]
    exact full

end Ops.Model.ArrayData

namespace ZFAD
variable {R : V → V → Prop} (z : ZFAD R) {I D q L a f S J K U : V}
set_option maxHeartbeats 5000000

/-- One internal test of all the conditional statements, obtained by
quantifying over the possible graphs for each position separately. -/
theorem fibers_internal (d : z.model.Degrees D q L) (A : z.model.ArrayData D q I a)
    (dec : A.ZeroOne)
    (ff : z.ops.IsFun f (z.model.prod S (z.model.space I D)) (z.model.space J D))
    (K : V) :
    z.ops.Internal S (fun s => ∀ j : z.ops.El J, ∀ C, z.ops.Column I K j.val C →
      A.FiberConst f s.val j.val C) := by
  have eq (s : z.ops.El S) (j C : V) (col : z.ops.Column I K j C) :
      A.Works S f s.val j C ↔ A.FiberConst f s.val j C := by
    rw [A.works_iff]
    constructor
    · rintro ⟨G,fg,full⟩
      exact z.fiber_of_factor_test d A (fun _ e => ((col _).mp e).1) fg s.property full
    · intro good
      obtain ⟨G,fg,ok⟩ := z.fiber_uniform d A dec ff col
      exact ⟨G,fg,ok _ s.property good⟩
  let P := fun s => ∀ j, z.ops.E j J → ∀ C, z.ops.Column I K j C → A.Works S f s j C
  refine z.model.intro_test S P ?_ ?_
  · unfold P Ops.Column Ops.Model.ArrayData.Works Ops.Cross Ops.IsFun Ops.Restriction Ops.Output
    zf_form
  · intro s
    constructor
    · exact fun p j C col => (eq s _ _ col).mp (p _ j.property C col)
    · exact fun p j hj C col => (eq s _ _ col).mpr (p ⟨j,hj⟩ C col)

theorem fiber_patterns (d : z.model.Degrees D q L) (A : z.model.ArrayData D q I a)
    (u : z.ops.Ultra S U) (dec : A.ZeroOne)
    (ff : z.ops.IsFun f (z.model.prod S (z.model.space I D)) (z.model.space J D))
    (recK : A.Recorded J S U L f K)
    (fibers : z.ops.Mass S U fun s => ∀ j : z.ops.El J, ∀ C, z.ops.Column I K j.val C →
      A.FiberConst f s.val j.val C) :
    z.ops.Mass S U (fun s => ∀ j : z.ops.El J, A.Pattern L K f s.val j.val) := by
  obtain ⟨X,hx,rx⟩ := recK
  obtain ⟨Y,hy,ry⟩ := fibers
  obtain ⟨W,hw,ew⟩ := u.meet X Y hx hy
  obtain ⟨Z,rz⟩ := A.patterns_internal S J L K f
  refine ⟨Z,u.mono W Z rz.1 ?_ hw,rz⟩
  intro s sw
  let p : z.ops.El S := ⟨s,u.typed _ hw _ sw⟩
  obtain ⟨sx,sy⟩ := (ew s).mp sw
  have inc := (rx.2 p).mp sx
  have good := (ry.2 p).mp sy
  apply (rz.2 p).mpr
  intro j
  obtain ⟨C,col⟩ := z.model.sep I (fun i => z.ops.App K i j.val) (by zf_form)
  obtain ⟨G,fg,ok⟩ := z.fiber_uniform d A dec ff col
  refine z.swap_pattern_of_factor d A ff p.property j.property ?_ col fg
    (ok _ p.property (good j _ col))
  intro k hk
  obtain ⟨O,co,hit⟩ := inc k hk
  exact ⟨O,co,fun x => (hit x).imp_left fun ht i => ht i j⟩

/-- The two column obligations split into finiteness, simultaneous
conditional constancy on an outer large set, and the same constancy at
every patterned parameter. The last clause covers parameters outside
the large set, as required by the quantifiers of Factors. -/
theorem fiber_table_iff (d : z.model.Degrees D q L) (A : z.model.ArrayData D q I a)
    (u : z.ops.Ultra S U) (dec : A.ZeroOne)
    (ff : z.ops.IsFun f (z.model.prod S (z.model.space I D)) (z.model.space J D))
    (recK : A.Recorded J S U L f K) :
    ((∀ j, R j J → ∃ C, z.ops.Column I K j C ∧ z.ops.Finite C ∧ A.Factors S L K f j C) ∧
      z.ops.Mass S U (fun s => ∀ j : z.ops.El J, A.Pattern L K f s.val j.val)) ↔
    (∀ j, R j J → ∃ C, z.ops.Column I K j C ∧ z.ops.Finite C) ∧
    z.ops.Mass S U (fun s => ∀ j : z.ops.El J, ∀ C, z.ops.Column I K j.val C →
      A.FiberConst f s.val j.val C) ∧
    (∀ s j C, R s S → R j J → z.ops.Column I K j C → A.Pattern L K f s j →
      A.FiberConst f s j C) := by
  constructor
  · rintro ⟨columns,pat⟩
    have all (s j C) (hs : R s S) (hj : R j J) (col : z.ops.Column I K j C)
        (ps : A.Pattern L K f s j) : A.FiberConst f s j C := by
      obtain ⟨C',col',_,fac⟩ := columns j hj
      have eq : C = C' := z.model.ext fun i => (col i).trans (col' i).symm
      subst C'
      exact (z.fiber_factors_iff d A dec ff col).mp fac s hs ps
    refine ⟨?_,?_,all⟩
    · intro j hj
      obtain ⟨C,col,fin,_⟩ := columns j hj
      exact ⟨C,col,fin⟩
    · exact (z.model.mass_ultra u).mono _ _ (A.patterns_internal S J L K f)
        (z.fibers_internal d A dec ff K)
        (fun s ps j C col => all _ _ _ s.property j.property col (ps j)) pat
  · rintro ⟨columns,fibers,all⟩
    refine ⟨?_,z.fiber_patterns d A u dec ff recK fibers⟩
    intro j hj
    obtain ⟨C,col,fin⟩ := columns j hj
    exact ⟨C,col,fin,(z.fiber_factors_iff d A dec ff col).mpr
      (fun s hs => all s j C hs hj col)⟩

end ZFAD
end IU872.ZF
