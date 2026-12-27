import ChartMass874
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
open IU862.Native.Bridge IU822Internal.DiagProb
open IU.SmallTests.DMeasure
abbrev coinGraph (B : Model.{u}) (μ : B.obj) := lawLift B (translatedFamily B) μ

theorem sm_app : IU822Internal.app g x y ↔ IU.SmallTests.Get g x y :=
  app_iff.trans sm_get.symm

theorem dyadic_power (j : N B) (h : twoPower j.v y) : y = (IU821FO.pow j).v := by
  obtain ⟨_,_,m,f,Y,o,u,_,h,z',p,a,q,s⟩ := h
  obtain rfl := zero_iff.mp z'
  obtain rfl := succ_iff.mp p
  have hf := graph_iff.mp h
  have v (n : N B) : n ≤ j → read B f n.v = (IU821FO.pow n).v := by
    apply D.ind (r:=fun i => i ≤ j → read B f i.v = (IU821FO.pow i).v) _ _ _ n
    · have i := Num.norm (V.root B)
      exact (i.le (Num.const j)).imp (((V.const f).rd i.v).eq
        (IU821FO.stretchD (Num.const 1) i).v)
    · intro _
      rw [IU821FO.pow,IU821FO.stretch_zero]
      exact ((app_read hf).mp a).2.symm
    · intro i ih l
      have w := Sle.mp l
      obtain ⟨r,c,d,t,r1,r2,h⟩ := s _ w
      obtain rfl := succ_iff.mp t
      have e := ((app_read hf).mp r1).2.trans (ih (le_of_lt w))
      subst c
      rw [IU821FO.pow,IU821FO.stretch_s]
      exact ((app_read hf).mp r2).2.symm.trans ((add_iff _ _).mp h)
  exact ((app_read hf).mp q).2.trans (v j (refl _))

include z
theorem code_graph : IU822Internal.graph g X Y ↔ B.Map g X Y := by
  rw [graph_iff]
  constructor
  · intro g'
    have r (x) (m : B.mem x X) : B.app g x = read B g x := by
      apply z.application _ _ _ ((g'.1 _).mpr ⟨_,m,rfl⟩)
      intro b k
      obtain ⟨i,_,e⟩ := (g'.1 _).mp k
      obtain ⟨rfl,t⟩ := op_inj (M:=B) e
      exact t
    constructor
    · intro t p
      obtain ⟨i,a,rfl⟩ := (g'.1 _).mp p
      exact ⟨_,a,by rw [r _ a]⟩
    · intro x m
      rw [r _ m]
      exact ⟨g'.2 _ m,(g'.1 _).mpr ⟨_,m,rfl⟩⟩
  · intro h
    refine ⟨?_,fun x m => (on_map z h m).symm ▸ (h.2 _ m).1⟩
    intro t
    constructor
    · intro p
      obtain ⟨i,a,rfl⟩ := h.1 _ p
      exact ⟨_,a,by rw [on_map z h a]⟩
    · rintro ⟨i,a,rfl⟩
      rw [on_map z h a]
      exact (h.2 _ a).2

theorem codes_binary (hc : maps B.toSets B.omega B.two C) :
    IU822Internal.binary x ↔ B.mem x C := by
  have t : IU822Internal.isTwo B.two := by
    intro b
    rw [mem_iff,bit_iff]
    exact (z.succ_mem b _).trans (or_congr
      ((z.succ_mem b _).trans (or_iff_right (B.empty_spec _))) Iff.rfl)
  constructor
  · rintro ⟨w,u,k,j,b⟩
    obtain rfl := omega_iff.mp k
    have e : u = B.two := B.ext _ _ fun x => (j x).trans (t x).symm
    subst u
    exact (hc _).mpr ((code_graph z).mp b)
  · exact fun m => ⟨_,_,native_omega B,t,(code_graph z).mpr ((hc _).mp m)⟩

#print axioms dyadic_power
#print axioms code_graph
#print axioms codes_binary
end IU874.Link
