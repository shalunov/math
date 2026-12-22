module
public import StrictAffineAtlas16
@[expose] public section
noncomputable section
open Set Filter Topology
open scoped Classical
namespace EAC.ResultI.Toric16.FiniteAtlas
open StrictCone Return14 Normal14
variable {n d:ℕ} {W V:Set (Point n)} {R:Point n→Prop}

theorem flip_dom {T:Type} {S:Set T} (s:Fin d→Bool) (v:T→Vec d) (tor:∀p∈S,Torus (v p))
    (dom:Dominant S v):Dominant S (flip s∘v):=by
  intro f pf zero
  obtain ⟨A,D,pa,_,rat⟩:=flip_fraction s pf
  have vanish (x:Vec d):A x=0:=dom A pa (fun p hp=>by
    rw [←(rat (v p) (tor p hp)).2]
    change f ((flip s∘v) p)*D (v p)=0
    rw [zero p hp,zero_mul]) x
  have ve:{z:Vec d|Torus z}⊆{z|f z=0}:=by
    intro z tz
    have e:=rat (flip s z) (flip_torus s tz)
    have eq: f z*D (flip s z)=0:=by
      have eq:=e.2.trans (vanish _)
      simpa only [Function.comp_apply,flip_twice] using eq
    exact (mul_eq_zero.mp eq).resolve_right e.1
  obtain ⟨P,e⟩:=as_polynomial pf
  have ct:Continuous f:=by rw [funext e];exact continuous_iff_continuousAt.mpr fun _=>(polynomial_analytic P _).continuousAt
  exact fun z=>closure_minimal ve (isClosed_eq ct continuous_const) (Weighted15.dense_full_torus d z)

theorem chart_lower (wc:ClosedG W) (s:Fin n→Bool):
    AtLeast (chartVar W s) id d ↔ AtLeast W Prod.snd d:=by
  classical
  constructor
  · rintro ⟨j,dom⟩
    let v (p:Point n):Vec d:=fun i=>flip s p.2 (j i)
    have d0:Dominant W v:=by
      intro f pf van;apply dom f pf
      intro y hy;exact hy _ (pf.comp (fun t i=>t (j i)) (fun i=>.x _)) (by rintro _ ⟨_,⟨p,hp,rfl⟩,rfl⟩;exact van p hp)
    have d1:=flip_dom (s∘j) v (fun p hp i=>flip_torus s (wc.1 p hp) (j i)) d0
    refine ⟨j,?_⟩
    have same:flip (s∘j)∘v=fun p i=>p.2 (j i):=by
      ext p i;change (flip s (flip s p.2)) (j i)=p.2 (j i);rw [flip_twice]
    rwa [same] at d1
  rintro ⟨j,dom⟩
  have df:=flip_dom (s∘j) (fun p:Point n=>fun i=>p.2 (j i)) (fun p hp i=>wc.1 p hp (j i)) dom
  refine ⟨j,?_⟩
  intro f pf van;apply df f pf
  intro p hp;exact van _ (to_hull (show flip s p.2∈locus W s from ⟨_,⟨p,hp,rfl⟩,rfl⟩))

theorem chart_degree (fib:FiberModel V R W) (s:Fin n→Bool):
    Algebra.trdeg ℂ (CoordRing (chartVar W s))=((n-2:ℕ):Cardinal):=by
  apply le_antisymm
  · apply coordinate_degree _ (chart_prime fib s) (fun hi=>fib.codim.2 ((chart_lower fib.closed s).mp hi))
  exact Freeze15.lower_degree _ ((chart_lower fib.closed s).mpr fib.codim.1)
end EAC.ResultI.Toric16.FiniteAtlas
end
