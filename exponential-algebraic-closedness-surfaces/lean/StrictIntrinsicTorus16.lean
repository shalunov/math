module
public import StrictGlobalMarks16
@[expose] public section
noncomputable section
open Set Filter Topology Metric MvPolynomial
open scoped Classical
namespace EAC.ResultI.Toric16.General16
open StrictCone Normal14 Return14 Blow Toric16.Cauchy FiniteAtlas
variable {n d:ℕ} {J:Type} [Fintype J] {W V:Set (Point n)} {R:Point n→Prop}
/-- Intrinsic affine torus variety with recorded ordinary dimension; no
relative EAC selection or defect condition is required. -/
structure Model (W:Set (Point n)) (d:ℕ):Prop where
  closed:ClosedG W
  irred:Irred W
  fixed:∃x,∀p∈W,p.1=x
  codim:AtLeast W Prod.snd d ∧ ¬AtLeast W Prod.snd (d+1)
theorem Model.of_fiber (fib:FiberModel V R W):Model W (n-2):=⟨fib.closed,fib.irred,fib.fixed,fib.codim⟩

theorem actual_trace_gen (fiber:Model W d) (s:Fin n→Bool) {u:Vec n}
    (ht:Torus u) : u∈chartVar W s ↔ u∈locus W s := by
  classical
  refine ⟨?_,fun h=>to_hull h⟩
  intro hu
  obtain ⟨a,fix⟩:=fiber.fixed
  have hW:(a,flip s u)∈W:=by
    apply fiber.closed.2 _ (flip_torus s ht)
    intro f pf van
    let g:Vec n→ℂ:=fun y=>f (Sum.elim a y)
    have pg:Poly g:=pf.comp (fun y=>Sum.elim a y) (fun i=>by cases i with | inl i=>exact .c _ | inr k=>exact .x _)
    obtain ⟨P,D,pp,pd,rat⟩:=flip_fraction s pg
    have va:∀y∈locus W s,P y=0:=by
      rintro _ ⟨_,⟨w,hw,rfl⟩,rfl⟩
      rw [←(rat _ (flip_torus s (fiber.closed.1 _ hw))).2]
      change g (flip s (flip s w.2))*_=0;rw [flip_twice]
      have e:g w.2=f (coords w):=by unfold g coords;rw [fix w hw]
      rw [e,van w hw,zero_mul]
    exact (mul_eq_zero.mp ((rat _ ht).2.trans (hu _ pp va))).resolve_right (rat _ ht).1
  exact ⟨_,⟨_,hW,rfl⟩,flip_twice s u⟩

theorem chart_prime_gen (fiber:Model W d) (s:Fin n→Bool) : ClosedPrime (chartVar W s) := by
  classical
  obtain ⟨w,hw⟩:=fiber.irred.1
  refine ⟨⟨_,to_hull (show flip s w.2∈locus W s from ⟨_,⟨w,hw,rfl⟩,rfl⟩)⟩,?_,?_⟩
  · intro u h f fp van;exact h f fp (fun x hx=>hx f fp van)
  intro f g pf pg vanished
  obtain ⟨A,B,pa,pb,ra⟩:=flip_fraction s pf
  obtain ⟨C,D,pc,pd,rc⟩:=flip_fraction s pg
  let snd:=fun p:Coord n→ℂ=>p∘Sum.inr
  have pA:Poly (A∘snd):=pa.comp snd (fun i=>.x (Sum.inr i))
  have pC:Poly (C∘snd):=pc.comp snd (fun i=>.x (Sum.inr i))
  obtain l|r:=fiber.irred.2 _ _ pA pC (by
    intro x hx;change A x.2*C x.2=0
    have tor:=fiber.closed.1 _ hx
    rw [←(ra _ tor).2,←(rc _ tor).2]
    have z:=vanished (flip s x.2) (to_hull ⟨_,⟨x,hx,rfl⟩,rfl⟩)
    change f (flip s x.2)*_* (g (flip s x.2)*_)=0
    linear_combination B x.2*D x.2*z)
  · left;intro x hx;apply hx _ pf;rintro _ ⟨_,⟨u,hu,rfl⟩,rfl⟩
    have h:=ra _ (fiber.closed.1 _ hu);exact (mul_eq_zero.mp (h.2.trans (l _ hu))).resolve_right h.1
  right;intro x hx;apply hx _ pg;rintro _ ⟨_,⟨u,hu,rfl⟩,rfl⟩
  have h:=rc _ (fiber.closed.1 _ hu);exact (mul_eq_zero.mp (h.2.trans (r _ hu))).resolve_right h.1
theorem euclidean_equals_algebraic_gen (fiber:Model W d) (s:Fin n→Bool):
    closure (locus W s)=chartVar W s := by
  refine le_antisymm (closure_minimal to_hull (hull_closed _)) ?_
  obtain ⟨w,hw⟩:=fiber.irred.1
  have live:flip s w.2∈locus W s:=⟨_,⟨w,hw,rfl⟩,rfl⟩
  have den:=torus_dense (chart_prime_gen fiber s) (to_hull live) (torus_locus fiber.closed s live)
  exact den.trans (closure_mono (fun z hz=>(actual_trace_gen fiber s hz.2).mp hz.1))

theorem affine_charts_gen (fiber:Model W d) (s:Fin n→Bool):
    cubeChart s ⁻¹' compactify (Prod.snd '' W)=chartVar W s := by
  rw [chart_eq s (by rintro _ ⟨w,hw,rfl⟩;exact fiber.closed.1 _ hw)]
  exact euclidean_equals_algebraic_gen fiber s
theorem chart_degree_gen (fib:Model W d) (s:Fin n→Bool):
    Algebra.trdeg ℂ (CoordRing (chartVar W s))=((d:ℕ):Cardinal):=by
  apply le_antisymm
  · apply coordinate_degree _ (chart_prime_gen fib s) (fun hi=>fib.codim.2 ((chart_lower fib.closed s).mp hi))
  exact Freeze15.lower_degree _ ((chart_lower fib.closed s).mpr fib.codim.1)
end EAC.ResultI.Toric16.General16
end
