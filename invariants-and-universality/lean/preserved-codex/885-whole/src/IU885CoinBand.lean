import IU885BandFactor
/-! Recover the exact lower cost of a band from the original coin's upper
cost on its complement. No second probability graph is introduced. -/
namespace InvariantsUniversality.Internal884.Q885.Split
open ZF InvariantsUniversality.Internal884.Bind Transfer
open IU822Internal.Budget
universe u
variable {M : Type u} [lang.Structure M] [ZF M]
set_option maxRecDepth 10000
set_option maxHeartbeats 6000000

open IU822Internal.Fair (Q below coverQ capQ)
open IU822Internal.DiagProb
open IU822Internal.Fair (twoPower_exists)
variable {c f μ n D V A B x X : M}

theorem band_read (b : Band n D A) (t : Tape x) : x ∈ₘ A ↔ cap x n ∈ₘ D := by
  rw [b,and_iff_right t]
  constructor
  · rintro ⟨w,e,l⟩
    have q : w = cap x n := ZF.ext (fun i => (l i).trans (mem_cap x n i).symm)
    exact q ▸ e
  · exact fun g => ⟨_,g,mem_cap x n⟩

theorem coin_lower (h : Law c f μ) (ad : AD M) (k : n ∈ₘ ωₘ)
    (s : Sub D (power n)) (b : Band n D A) (e : edge μ A x)
    {q : Price M} (u : ¬code q ∈ₘ x) :
    (⟨card D,card (power n),count_power_pos k⟩ : Price M) ≤ q := by
  have kp := (k_nat _ k).power
  obtain ⟨E,v,w,un,j⟩ := part s
  obtain ⟨B,a⟩ := make_band n E
  have join' : IU845.Union B A (power ωₘ) := by
    intro r
    constructor
    · intro t
      have g : cap r n ∈ₘ power n := power_spec.mpr (fun _ i => ((mem_cap _ _ _).mp i).2)
      exact ((un _).mp g).imp (band_read a (power_spec.mp t)).mpr (band_read b (power_spec.mp t)).mpr
    · exact fun t => t.elim (a.sub _) (b.sub _)
  have dis : IU845.Disjoint B A := by
    intro r i l
    have t := power_spec.mp (a.sub r i)
    exact j _ ((band_read a t).mp i) ((band_read b t).mp l)
  have ke := Column.k_subset kp v
  have kd := Column.k_subset kp s
  obtain ⟨y,g⟩ := h.graph.get (a.borel k)
  let d := card (power n)
  have p : 0 < d := count_power_pos k
  let r : Price M := ⟨card E,d,p⟩
  obtain ⟨z,t⟩ := twoPower_exists (zf822 M) (nat822.mpr k)
  have eq : z = d.val := (sizeAt kp).mp ⟨nat822.mp t.2.1,power_count t⟩
  subst z
  have r' : ¬code r ∈ₘ y := fun m => h.band_bound ad k p t (nat822.mp (card E).ok)
    E B y ((sizeAt ke).mpr rfl).2 v a g (edge_iff.mpr m)
  apply Q.not_lt.mp
  intro m
  have lt : r + q < 1 := by
    apply lt_of_lt_of_le ((Q.add_lt_add_iff_left r).mpr m)
    apply le_trans (Q.add_same _ _ p).1
    change (card E+card D)*1 ≤ 1*d
    rw [mul_one,one_mul,←sum_card ke kd j un]
  exact h.bound_union ad join' dis g e h.full r q (r+q) r' u le_rfl
    ((IU851.Join.one845 (model M) _).mpr (price_frac lt))

theorem covered_cost (h : Law c f μ) (ad : AD M) (k : n ∈ₘ ωₘ)
    (s : Sub D (power n)) (b : Band n D A)
    {q : Price M} (r : Image f A X) (cap' : coverQ X q) :
    (⟨card D,card (power n),count_power_pos k⟩ : Price M) ≤ q := by
  obtain ⟨x,e⟩ := h.graph.get (b.borel k)
  exact coin_lower h ad k s b e fun l =>
    ((price_read ((h.entry (b.borel k) r).mp e) q).mp l).not_cover cap'

