import Turns874
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1100000
set_option maxRecDepth 4000
open IU16410 IU823FO Classical
noncomputable section
universe u
namespace IU874.Link
variable {B : Model.{u}} {Γ : Type u} {A : Ctx B Γ}
variable {p q : Fn B} {n : N B}

def weave (p q : Fn B) (i : N B) :=
  if hi (div2 i) = 0 then p (lo (div2 i)) else q (lo (div2 i))

theorem weave_even (p q : Fn B) (i : N B) : weave p q (ev i) = p i := by
  simp only [weave,div_even,lo_cp,hi_cp,ite_true]
theorem weave_odd (p q : Fn B) (i : N B) : weave p q (S (ev i)) = q i := by
  simp only [weave,div_odd,lo_cp,hi_cp,ite_eq_right nz]

theorem weave_d {p q : Γ → Fn B} (a : FnV A p) (b : FnV A q) :
    FnV A (fun t => weave (p t) (q t)) :=
  let h := halfNum (Num.norm (V.last A))
  Num.cond (h.hi.eq (Num.const 0)) (a.up.call h.lo) (b.up.call h.lo)

theorem weave_in (hp : Inside p) (hq : Inside q) : Inside (weave p q) :=
  (weave_d (A:=base B) (FnV.fixed hp) (FnV.fixed hq)).internal B.empty

def columns (B : Model.{u}) (f : B.obj) :=
  B.ordered (graphOf (fun i => val B f (ev i))) (graphOf (fun i => val B f (S (ev i))))

theorem columns_d (B : Model.{u}) : V (base B) (columns B) := by
  let a := Num.norm (V.last (base B))
  have l : FnV (base B) (fun t i => val B t (ev i)) := Num.val (V.root B).up (a.add a)
  have r : FnV (base B) (fun t i => val B t (S (ev i))) := Num.val (V.root B).up (a.add a).s
  exact l.graph.ord r.graph

theorem columns_spec (hp : Inside p) (hq : Inside q) (W : B.obj) :
    B.mem (columns B (graphOf (weave p q))) W ↔
      ∃ t, pairPlay p q t ∧ B.mem t W := by
  unfold columns
  rw [(weave_in hp hq).graph.fun_eq]
  simp only [weave_even,weave_odd]
  constructor
  · exact fun h => ⟨_,⟨_,_,hp.graph,hq.graph,rfl⟩,h⟩
  · rintro ⟨_,⟨f,g,a,b,rfl⟩,h⟩
    rw [hp.graph.eq a,hq.graph.eq b]
    exact h

theorem alternate_payoff (z : ZF B.toSets) (W : B.obj) :
    ∃ P, (∀ x, B.mem x P → B.Map x B.omega B.omega) ∧
      ∀ p q : Fn B, Inside p → Inside q →
      (B.mem (graphOf (weave p q)) P ↔ ∃ t, pairPlay p q t ∧ B.mem t W) := by
  obtain ⟨T,m⟩ := z.maps_exists B.omega B.omega
  obtain ⟨P,h⟩ := sep T ((columns_d B).mem (V.const W))
  refine ⟨P,fun _ e => (m _).mp (((h _).mp e).1),fun p q hp hq => ?_⟩
  exact (h _).trans ((and_iff_right ((m _).mpr (graph_map z (weave_in hp hq).graph))).trans
    (columns_spec hp hq W))

#print axioms alternate_payoff
end IU874.Link
