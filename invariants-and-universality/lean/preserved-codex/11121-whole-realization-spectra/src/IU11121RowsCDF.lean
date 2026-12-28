import IU11121RowsRays
import IU11122RationalInterval
set_option maxHeartbeats 15000000
set_option maxRecDepth 5500
open IU16410 IU16410.ZFCModel
namespace IU11121.Spectra.FreshRows
open IU11121.ProductSpace IU11121.Extension IU11121.Forcing
open IU11121.Spectra.Recursive.Fresh
noncomputable section
variable {V : ZFCModel.{0}} {j k x y b c u v w a d e f g p q r t s i n l h z o m : V.obj}
variable {S T U A B C D E F I J K L X Y Z Q μ ν ρ : V.obj}
variable {W W' : ZFCModel.{0}} {R : RandomOver V W k} {R' : RandomOver V W' l}
variable {α β γ δ M : N V}

open IU11121.Spectra.Recursive
variable {A₁ B₁ C₁ x₁ y₁ v₁ : W.obj}
  {A₂ B₂ C₂ x₂ y₂ v₂ G₂ : W'.obj}


theorem union_right (pr : Probability V.toSets i b μ) (ma : V.mem a b)
    (dif : Diff V.toSets i a d) :
    Add V.toSets (V.app μ d) (V.app μ a) (V.app μ i) := by
  refine pr.2.2.2.2.2.1 _ _ _ (pr.1.2.2.1 _ _ _ pr.1.2.1 ma dif) ma
    (fun _ m => ((dif _).mp m).2) ?_
  intro z
  rw [dif]
  have := (V.laws.power_spec _ _).mp (pr.1.1 _ ma) z
  tauto

theorem small_ray (l : Leb V.toSets i b μ) (pr : Probability V.toSets y c ν)
    (tab : RayTable V i y c f r) (mu : V.mem u i) :
    ∃ t, V.mem t i ∧ V.sub (V.app ν (V.app r t)) u := by
  obtain ⟨a,ray⟩ := ray_at V i u
  have ma := l.1.2.2.1 _ ⟨_,mu,ray⟩
  have eq := l.2.2 _ _ mu ray
  obtain ⟨d,dif⟩ := difference V.laws i a
  have prob := l.2.1
  obtain ⟨md,sum⟩ := difference_law prob prob.1.2.1 ma
    ((V.laws.power_spec _ _).mp (prob.1.1 _ ma)) dif
  rw [eq] at sum
  have cd := prob.2.2.1 _ md
  have ci := prob.2.2.1 _ prob.1.2.1
  have sub := IU11122.measure_mono prob md prob.1.2.1 ((V.laws.power_spec _ _).mp (prob.1.1 _ md))
  have less : LT V.toSets (V.app μ d) (V.app μ i) := by
    refine ⟨sub,fun h => interval_positive l.1.1 mu ?_⟩
    rw [← eq]
    exact IU11122.cancel_mass cd (prob.2.2.1 _ ma) ci (union_right prob ma dif) (by
      rw [h];exact fun _ m => m)
  obtain ⟨q,mq,miss⟩ := (cut_strict cd ci).mp less
  have full := same_unit prob.2.2.2.2.1 pr.2.2.2.2.1
  obtain ⟨H,base⟩ := ray_base l.1.1
  obtain ⟨e,me,_⟩ := base_below l.1.1 base mu
  obtain ⟨T,hT⟩ := V.relate H c (push r (V.env y))
    (fun z => ∃ a, V.atPair (z 2) (z 0) a ∧ Diff V.toSets (z 3) a (z 1))
    (by unfold Diff; sets16410)
  change V.Rel H c T (fun t s => ∃ a, V.atPair r t a ∧ Diff V.toSets y a s) at hT
  have rd {t s} (h : ∃ a, V.atPair r t a ∧ Diff V.toSets y a s) :
      Diff V.toSets y (V.app r t) s := by
    obtain ⟨a,ta,d⟩ := h
    rw [map_at tab.2.1 ta]
    exact d
  have all (t) (mt : V.mem t H) :
      ∃ s, V.mem s c ∧ ∃ a, V.atPair r t a ∧ Diff V.toSets y a s := by
    obtain ⟨s,ds⟩ := difference V.laws y (V.app r t)
    have m := tab.2.1.2 _ (base.1 _ mt)
    exact ⟨s,pr.1.2.2.1 _ _ _ pr.1.2.1 m.1 ds,_,m.2,ds⟩
  have cover (z) : V.mem z y ↔ ∃ t, V.mem t H ∧ ∀ s,
      (∃ a, V.atPair r t a ∧ Diff V.toSets y a s) → V.mem z s := by
    constructor
    · intro mz
      obtain ⟨w,mw,lt⟩ := base_below l.1.1 base (tab.1.2 _ mz).1
      exact ⟨_,mw,fun _ h => (rd h _).mpr ⟨mz,fun m =>
        strict_no lt ((tab.2.2 _ (base.1 _ mw) _).mp m).2.1⟩⟩
    rintro ⟨t,mt,h⟩
    obtain ⟨s,_,ds⟩ := all _ mt
    exact ((rd ds z).mp (h _ ds)).1
  obtain ⟨w,s,mw,ms,ds,hit⟩ := chain_cover pr base.2.1 ⟨_,me⟩ hT all (by
    intro t j a d mt mj ha hd
    rcases ray_chain l.1.1 tab (base.1 _ mt) (base.1 _ mj) with h|h
    · right
      intro z m
      obtain ⟨n,no⟩ := (rd hd z).mp m
      exact (rd ha z).mpr ⟨n,fun k => no (h _ k)⟩
    left
    intro z m
    obtain ⟨n,no⟩ := (rd ha z).mp m
    exact (rd hd z).mpr ⟨n,fun k => no (h _ k)⟩)
    (fun _ _ _ _ h k => V.laws.ext _ _ fun z => (rd h z).trans (rd k z).symm)
    cover (q := q) (full ▸ mq)
  have wi := base.1 _ mw
  have wr := (tab.2.1.2 _ wi).1
  have cs := pr.2.2.1 _ ms
  have sw := (difference_law pr pr.1.2.1 wr ((V.laws.power_spec _ _).mp (pr.1.1 _ wr)) (rd ds)).2
  rw [← full] at sw
  have cw := pr.2.2.1 _ wr
  have cu := interval_cut l.1.1 mu
  exact ⟨_,wi,(cut_total cw cu).resolve_right fun h =>
    miss (sum_reversal cu cd cw cs ci sum sw h _ hit)⟩

end
end IU11121.Spectra.FreshRows
