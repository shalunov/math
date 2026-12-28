import S4104Obstruction
import IU4102WordBijections
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 3000
namespace IU4104.Successive
open IU4102 IU4103 IU4103.Form IU4101 IU4102.Native
universe u
variable {V : Type u} [Membership V V]
variable {w a L C E Q θ K P j m z o : V}

theorem classFromImage (H : ZF V) (ha : ord a) (dom : internal (row Q a))
    (lo : Attained Q P a) (h : CutPullback Q a P θ K j m)
    {b : V} (u : sup j θ b) (e : void b) :
    ∃ A, cls (row Q a) (meet K θ) A ∧
      (∀ x v, val m x v → v ∈ A) ∧
      ∃ f, graph f (row Q a) (el A) ∧ inj f ∧ onto f (el A) := by
  obtain ⟨x,hx⟩ := inhabitedTop H ha lo
  obtain ⟨t,xt⟩ := total h.2.1 hx
  obtain ⟨D,d⟩ := dom
  obtain ⟨A,g⟩ := sep H D (meet K θ t) (meetF 1 2 3 0) (push K (push θ fun _ => t))
    (by intro; simp only [meetS,push])
  have c : cls (row Q a) (meet K θ) A := ⟨t,(typed h.2.1 xt).2,fun v =>
    (g v).trans (and_congr_left fun _ => d v)⟩
  have all (y v : V) (yv : val m y v) : v ∈ A :=
    (g v).mpr ⟨(d _).mpr (typed h.2.1 yv).2,
      (pullbackMeet h (fun _ k => k) u xt yv).mpr (fun i hi => (e i hi).elim)⟩
  have gm := retype (D:=el A) h.2.1 all
  have eq : row Q a = el D := funext fun v => propext (d v).symm
  have m' : maps m D A := by unfold maps; rw [← eq]; exact gm
  obtain ⟨r,gr,ir⟩ := incl (A:=el A) (B:=el D) H ⟨A,fun _ => Iff.rfl⟩
    (fun y l => ((g y).mp l).1)
  obtain ⟨f,gf,fi,fo,_⟩ := internalBernstein H m' ir gr h.2.2.1
  exact ⟨A,c,all,f,eq.symm ▸ (show graph f (el D) (el A) from gf),fi,fo⟩

/-- Exact conditional consumer. The supplied geometry, attained lower
intervals and common cut pullback concern this very Q, P and K. -/
theorem afterPullback (H : ZF V) (hw : omega w) (ha : ord a) (ot : ord θ)
    (lad : ladder w a L) (tw : tower w a L C E Q) (z0 : void z) (one : succ z o)
    (G : PrefixGeometry Q a P) (lo : Attained Q P a)
    (r : Observations Q a θ K) (h : CutPullback Q a P θ K j m)
    (n : NoNext Q a θ K o) : Joint Q a θ K := by
  obtain ⟨J,g,v,_⟩ := vanishingCuts H hw ha ot lad tw z0 one G lo r h n
  obtain ⟨b,e⟩ := total g.1 (show le θ θ from .inr rfl)
  obtain ⟨A,c,_,bf⟩ := classFromImage H ha (rowSet tw.2.2.1 (.inr rfl)) lo h
    ((g.2 _ _).mp e).2 (v _ _ e)
  exact ⟨A,c,bf⟩

/-- The pinned public canonization handoff. Only genuine same-space
simultaneous canonization is used. No countability condition on θ. -/
theorem afterCanonization (H : ZF V) {X B W p : V}
    (hw : omega w) (ha : ord a) (ot : ord θ)
    (lad : ladder w a L) (tw : tower w a L C E Q) (z0 : void z) (one : succ z o)
    (G : PrefixGeometry Q a P) (lo : Attained Q P a)
    (pr : Presentation w X B W a Q P p) (sim : Simultaneous w X B W a)
    (r : Observations Q a θ K) (n : NoNext Q a θ K o) : Joint Q a θ K := by
  obtain ⟨j,m,h⟩ := commonDescent H G pr sim ot (r.legalEmpty z0)
    (rowSet tw.2.2.1 (.inr rfl))
  exact afterPullback H hw ha ot lad tw z0 one G lo r h n

end IU4104.Successive
