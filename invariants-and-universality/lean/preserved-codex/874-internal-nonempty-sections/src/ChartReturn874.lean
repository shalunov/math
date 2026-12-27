import ChartPay874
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
open IU862.Native.Arithmetic IU862.Native.Iteration IU882
variable {k i j m : N B}

variable {I X Y U T R C Z F W H L e x y g : B.obj}
variable (z : ZF B.toSets)

variable {E D P K O a μ : B.obj}
open IU.SmallTests.DMeasure
include z

open IU892Transfer (native)
local notation "RZ" => native (sm_zf z) (sm_omega z)

theorem realize_paid {f : B.obj → B.obj} (v : V (base RZ) f) (X Y : B.obj)
    (a : ∀ t, B.mem t X → B.mem (f t) Y) :
    ∃ g, B.Map g X Y ∧ ∀ t, B.mem t X → B.app g t = f t := by
  obtain ⟨g,h⟩ := IU823FO.replace (M:=RZ) X ((V.root RZ).ord v)
  have ord (t y : B.obj) : (native (sm_zf z) (sm_omega z)).ordered t y = B.ordered t y :=
    sm_eq (B:=B) (IU892Transfer.ordered (sm_zf z) (sm_omega z) t y)
  apply z.map_from_graph (R:=fun x y => y = f x) _ (fun t _ => ⟨f t,rfl⟩)
    (fun t y m e => e.symm ▸ a t m) (fun _ _ _ _ u b => u.trans b.symm)
  refine ⟨g,fun t => ?_⟩
  constructor
  · intro r
    obtain ⟨x,m,p⟩ := (h _).mp r
    exact ⟨_,_,m,rfl,p.trans (ord _ _)⟩
  · rintro ⟨x,y,m,rfl,rfl⟩
    exact (h _).mpr ⟨_,m,(ord _ _).symm⟩

theorem word_pay (hc : maps B.toSets B.omega B.two C)
    (h : IU892Transfer.Fair (sm_zf z) (sm_omega z) μ C) (ck : Closed K C B.omega)
    (d : N RZ) (p : IU.SmallTests.PositiveAt μ K (1 : N RZ).v (IU821FO.pow d).v)
    (l : N B) (hu : maps B.toSets l.v B.two U) :
    ∃ g, B.Map g U (B.power (B.power (B.sUnion (B.pair U (IU821FO.pow d).v)))) ∧
      B.InjOn g U ∧ ∀ t, B.mem t U →
        ∃ u i y, B.mem u U ∧ B.mem i (IU821FO.pow d).v ∧ B.mem y K ∧
          B.sub u y ∧ B.app g t = B.ordered u i := by
  have hb : IU.SmallTests.Binary B.two :=
    ⟨B.empty,B.one,B.empty_spec,(z.succ_mem · _),(z.succ_mem · _)⟩
  have q : IU.SmallTests.PowerOf C B.omega B.two := fun t => (hc t).trans (sm_map z).symm
  have v : IU.SmallTests.PowerOf U l.v B.two := fun t => (hu t).trans (sm_map z).symm
  obtain ⟨f,a,t,j⟩ := payment (sm_zf z) (sm_omega z) hb q h
    (closed_borel (sm_zf z) (sm_omega z) (sm_cantor z hc) ck) d p ⟨l.v,l.ok⟩ v
  obtain ⟨g,m,r⟩ := realize_paid z a U (B.power (B.power (B.sUnion (B.pair U (IU821FO.pow d).v)))) (by
    intro x hx
    obtain ⟨u,i,y,b,c,_,_,e⟩ := t _ hx
    rw [sm_eq (B:=B) e]
    exact IU882.pair_bound (M:=B) b c)
  refine ⟨g,m,fun x y a b e => j x y a b ((r _ a).symm.trans (e.trans (r _ b))),?_⟩
  intro x hx
  obtain ⟨u,i,y,b,c,p',q',e⟩ := t _ hx
  exact ⟨u,i,y,b,c,p',q',(r _ hx).trans (sm_eq (B:=B) e)⟩

#print axioms realize_paid
#print axioms word_pay
end IU874.Link
