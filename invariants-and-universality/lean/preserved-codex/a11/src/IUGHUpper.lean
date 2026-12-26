import IUGHCapacity
import IUGHUpperTest
import IUIndex

/-! Upper bound for the full set of adjacency codes. Cardinality bounds
test finite degree and uniform diameter without negative reachability tests. -/
namespace IUA11
open Set MeasureTheory GH
set_option synthInstance.maxSize 4096
variable (X : Type) [MeasurableSpace X] [StandardBorelSpace X]

theorem target_iff_accept (c : Code) : c ∈ Target X ↔ ∃ w, Accept X c w := by
  constructor
  · rintro ⟨hc,⟨lf⟩,⟨D,hd⟩,d,dim⟩
    choose S b ms cov bnd using fun n : ℕ => dim (n+1) (Nat.succ_pos n)
    choose f hv hf using fun n i => codeExists (ms n i)
    let w : Covers := fun n k => if h : k < d+1 then f n ⟨k,h⟩ else 0
    have hw (n : ℕ) : (fun i : Fin (d+1) => w n i.val) = f n := by
      funext i
      simp only [w,dite_eq_left i.isLt]
    refine ⟨w,hc,⟨D,fun x => (small_iff _ _).mpr ⟨Set.toFinite ((graph X c).neighborSet x),hd x⟩⟩,
      d,fun n => ?_⟩
    rw [hw]
    obtain ⟨k,hk⟩ := bounds_small hd (b n)
    refine ⟨k,hv n,fun x _ => ?_,fun i => ?_⟩
    · obtain ⟨i,hi⟩ := cov n x
      exact ⟨i,by rwa [hf]⟩
    rw [hf]
    exact hk _ _ (bnd n i)
  rintro ⟨w,hc,⟨D,hd⟩,d,hw⟩
  refine ⟨hc,⟨fun x => ((small_iff _ _).mp (hd x)).1.fintype⟩,
    ⟨D,fun x => ((small_iff _ _).mp (hd x)).2⟩,d,?_⟩
  rintro (_|n) hr
  · omega
  obtain ⟨b,hv,cov,hb⟩ := hw n
  exact ⟨fun i => read X (w n i.val),(n+1)*b,
    fun i => AP.sections (f := fun _ : X => w n i.val) measurable_const (fun _ => hv i)
      measurable_id,fun x => cov x (mem_univ _),fun i => small_bound (hb i)⟩

theorem target_upper : Sigma12 (Target X) := by
  let := Choice.par_large
  have h : ¬ Countable Covers := by
    intro hn
    exact not_countable (α := Par) (Function.Injective.countable
      (f := fun v : Par => fun n (_ : ℕ) (_ : List ℕ) => v n)
      (fun _ _ h => funext fun i => congrFun (congrFun (congrFun h i) 0) []))
  let e : Par ≃ᵐ Covers := PolishSpace.measurableEquivOfNotCountable not_countable h
  refine ⟨{p | Accept X p.1 (e p.2)},?_,?_⟩
  · exact ((accept_failure X).pre
      (measurable_fst.prodMk (e.measurable.comp measurable_snd))).analytic
  intro c
  rw [target_iff_accept]
  exact ⟨fun ⟨w,hw⟩ => ⟨e.symm w,by simpa using hw⟩,fun ⟨v,hv⟩ => ⟨e v,hv⟩⟩

end IUA11
