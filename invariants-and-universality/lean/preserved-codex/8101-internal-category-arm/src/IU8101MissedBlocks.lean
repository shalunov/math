import IU8101BlockInduction

open IU16410 IU823FO IU8111 Classical
noncomputable section
namespace IU8101.FO
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
set_option maxHeartbeats 3200000
set_option maxRecDepth 6000

namespace ProductSpace
variable {B : ProductSpace M} {x y z : M.obj} {a b c n m : N M} {P Q : M.obj → Prop}
variable {I J U H K x' y' : M.obj}

variable {R E T Dm C F : M.obj}

/-- In an ergodic finite block the complement of the saturation
of a nonmeager Borel event is meager. -/
theorem Ergodic.saturate (u : B.Ergodic E) (ad : AD M)
    (h : CBER M B.X B.Dm B.C R E) (k : M.sub B.I (initial M n.v))
    (d : D (base M) P) (o : B.chart.Borel (fun x => P x.val)) (a : ¬ B.Small P) :
    B.Small (fun x => ¬ ∃ y, M.mem y B.Y ∧ q M B.X E B.I x = q M B.X E B.I y ∧ P y) := by
  let V₀ := cut B.chart P
  have z := test_of_borel (C:=B.chart) d o
  have f : B.chart.Borel (B.chart.test V₀) := fun S σ => ⟨_,z.2 S σ,fun _ => Iff.rfl⟩
  obtain ⟨W,_,b,l⟩ := finite_saturation ad h k ((bounded_chart h.codes k _).mpr f)
  have w (x) (hx : M.mem x B.Y) : M.mem x W ↔
      ∃ y, M.mem y B.Y ∧ q M B.X E B.I x = q M B.X E B.I y ∧ P y := by
    rw [l x hx]
    apply exists_congr
    intro y
    apply and_congr_right
    intro hy
    exact and_congr Iff.rfl (cut_iff B.chart d ⟨y,hy⟩)
  have t : B.Invariant E W := fun x y hx hy e => by rw [w _ hx,w _ hy,e]
  rcases u W b t with r|r
  · exact (a (r.mono fun x hx px => (w _ hx).mpr ⟨x,hx,rfl,px⟩)).elim
  exact r.mono (fun x hx v z => v ((w _ hx).mp z))

def Missed (B : ProductSpace M) (E I J T r y : M.obj) :=
  B.Positive I J T r ∧ ¬ ∃ v, M.mem v (B.block J).Y ∧
    q M B.X E J y = q M B.X E J v ∧ B.Sec I T r v

theorem missedD (B : ProductSpace M) (E I J T : M.obj) {r y : Γ → M.obj}
    (u : V A r) (v : V A y) : D A (fun t => B.Missed E I J T (r t) (y t)) := by
  apply D.and (B.positiveD _ _ (V.const _) u)
  apply D.neg
  apply D.ex
  apply D.and ((V.last _).mem (V.const _))
  exact (((qV (V.const _) (V.const _) (V.const _) v.up).eq
    (qV (V.const _) (V.const _) (V.const _) (V.last _))).and
    (B.secD _ (V.const _) u.up (V.last _)))

namespace Divides
variable (s : B.Divides I J)
include s

theorem missed (ad : AD M) (h : CBER M B.X B.Dm B.C R E)
    (k : M.sub B.I (initial M n.v)) (u : (B.block J).Ergodic E)
    (t : B.chart.Borel (B.chart.test T)) (hx : M.mem x (B.block I).Y) :
    (B.block J).Small (B.Missed E I J T x) := by
  by_cases l : B.Positive I J T x
  · have a : M.sub J (initial M n.v) := fun i v => k _ (s.other i v)
    have w := u.saturate ad h a (P:=B.Sec I T x)
      (B.secD _ (V.const _) (V.const _) (V.root M)) (s.fixed_borel hx t) l
    exact w.mono (fun _ _ b => b.2)
  exact small_empty _ (fun _ _ b => l b.1)

def Require (B : ProductSpace M) (E I J T t : M.obj) :=
  ∀ r, M.mem r (B.block I).Y → q M B.X E I r = rest M I t → B.Positive I J T r →
    ∃ w, M.mem w B.Y ∧ q M B.X E B.I w = t ∧ rest M I w = r ∧ M.mem w T

theorem missed_section (ad : AD M) (h : CBER M B.X B.Dm B.C R E)
    (k : M.sub B.I (initial M n.v)) (u : (B.block J).Ergodic E)
    (t : B.chart.Borel (B.chart.test T)) (hx : M.mem x (B.block I).Y) :
    (B.block J).Small (fun y => ¬ Require B E I J T (q M B.X E B.I (B.merge I x y))) := by
  have a : M.sub I (initial M n.v) := fun i v => k _ (s.sub i v)
  obtain ⟨_,_,F,_,g,_⟩ := total_graphs ad h a
  let r := fun i : N M => read M (read M F i.v) x
  have z (i) : M.mem (r i) (B.block I).Y := ((g.2.2 _ hx _).mpr ⟨i,rfl⟩).1
  have d : IU8111DC.FamilyD (fun i => B.Missed E I J T (r i)) :=
    fun i v => B.missedD _ _ _ _ (((V.const F).rd i.v).rd (V.const x)) v
  apply (small_countable ad d (fun i => s.missed ad h k u t (z i))).mono
  intro y hy v
  apply byContradiction
  intro l
  apply v
  intro a ha e b
  rw [← q_rest s.sub,(s.recover hx hy).1] at e
  obtain ⟨i,j⟩ := (g.2.2 _ hx a).mp ⟨ha,e.symm⟩
  have w : ¬ B.Missed E I J T a y := fun m => l ⟨i,by unfold r; rwa [j]⟩
  obtain ⟨c,hc,qc,p⟩ := not_not.mp (fun f => w ⟨b,f⟩)
  exact ⟨_,s.pair ha hc,(s.merge_q E ha hc hx hy).mpr ⟨e,qc.symm⟩,(s.recover ha hc).1,p⟩

end Divides
end ProductSpace
end IU8101.FO
