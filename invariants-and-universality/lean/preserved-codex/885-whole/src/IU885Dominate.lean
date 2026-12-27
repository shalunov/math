import IU885FiniteCore
/-! Quantitative domination on the complete Borel domain by an internal
finite-core exhaustion of each donor open cover. -/
namespace InvariantsUniversality.Internal884.Q885.Split
open ZF InvariantsUniversality.Internal884.Bind Transfer
open IU822Internal.Budget
universe u
variable {M : Type u} [lang.Structure M] [ZF M]
set_option maxRecDepth 10000
set_option maxHeartbeats 6000000

open IU822Internal.Fair (Q coverQ below_iff)
variable {Q' p W ρ F R g C A x y B i m G D X Y U S E c f μ : M}

def Twice (x y : M) := ∀ q : Price M, code (q+q) ∈ₘ x → code q ∈ₘ y

theorem cover_budget (h : RepresentativeLaw Q' p W ρ) (d : Ledger ρ C)
    (v : JointSeries C g F R) (j : MapOn G (power ωₘ) (power ωₘ))
    (t : ∀ x y, edge G x y → ReadBlocks R x y) (a : Law c f μ) (ad : AD M)
    (k : i ∈ₘ ωₘ) (o : Core f U i A) (b : Back G A B) (z : edge ρ B y)
    {q : Price M} (l : IU822Internal.DiagProb.openCantor U)
    (r : IU822Internal.Fair.capQ U q) : ¬code (q+q) ∈ₘ y := by
  obtain ⟨D,s,w⟩ := o.band
  obtain ⟨T,_,e⟩ := a.bij.inj.image w.sub
  have u := covered_cost a ad k (power_spec.mp s) w e (q:=q) ⟨U,l,o.image e,r⟩
  intro g'
  exact band_factor h d v j t k (power_spec.mp s) w b z
    (price_down (h.law.1.pair z).2 g'
      (le_trans (Q.add_same _ _ (count_power_pos k)).2 (Q.add_le_add u u)))

theorem leftover (h : RepresentativeLaw Q' p W ρ)
    (w : edge ρ X x) (k : edge ρ B y) (b : IU845.Diff X B Y)
    {z : M} (e : edge ρ Y z) {q r : Price M}
    (l : ¬code q ∈ₘ y) (o : ¬code r ∈ₘ z) : ¬code (q+r) ∈ₘ x := by
  have a := mem_cap X B
  obtain ⟨v,u⟩ := h.law.1.get (inter_borel (h.law.1.pair w).1 (h.law.1.pair k).1 a)
  have m := h.law.mono (IU851.Join.host (model M)) (IU851.Join.sameOmega (model M))
    u k (fun _ i => ((a _).mp i).2)
  have n : IU845.Union (cap X B) Y X := by
    intro i
    change i ∈ₘ X ↔ i ∈ₘ cap X B ∨ IU845.E i Y
    rw [a,b]
    change i ∈ₘ X ↔ i ∈ₘ X ∧ i ∈ₘ B ∨ i ∈ₘ X ∧ ¬i ∈ₘ B
    tauto
  exact h.cap_union n u e w q r (fun j => l (m _ j)) o

theorem spare {q w : Price M} (l : q+q < w) (z : w < 1) :
    ∃ a e : Price M, q < a ∧ 0 < e ∧ e < 1 ∧ a+a+e ≤ w := by
  obtain ⟨s,y,f⟩ := Q.gap l
  obtain ⟨e,g,k⟩ := Q.small_twice y
  have r : e ≤ s := le_trans (by simpa only [add_zero] using Q.add_le_add (le_refl e) e.nonneg) k.le
  have t : q+e+(q+e)+e ≤ w := by
    rw [add_add_add_comm q e q e]
    exact le_trans (Q.add_le_add (Q.add_le_add le_rfl k.le) r) f.le
  have h' : e ≤ q+e+(q+e)+e := by
    simpa only [zero_add] using Q.add_le_add (q+e+(q+e)).nonneg (le_refl e)
  exact ⟨q+e,e,by simpa only [add_zero] using (Q.add_lt_add_iff_left q).mpr g,
    g,lt_of_le_of_lt (h'.trans t) z,t⟩

theorem borel_domination (h : RepresentativeLaw Q' p W ρ) (d : Ledger ρ C)
    (v : JointSeries C g F R) (j : MapOn G (power ωₘ) (power ωₘ))
    (t : ∀ x y, edge G x y → ReadBlocks R x y) (a : Law c f μ) (ad : AD M)
    (k : edge μ B y) (b : Back G B X) (e : edge ρ X x) : Twice x y := by
  intro q u
  have l := (h.law.1.pair e).2
  obtain ⟨r,r',z⟩ := (l.2 _ (l.1 _ u)).mp u
  obtain ⟨w,rfl,sw⟩ := frac822 (l.1 _ r')
  obtain ⟨s,δ,n,pδ,dδ,bd⟩ := spare ((less_price _ _).mp z) sw
  obtain ⟨T,g',_,cv⟩ := a.image k
  refine (price_read cv q).mpr (below_iff.mpr ⟨s,n,?_⟩)
  rintro ⟨V,o,m,f'⟩
  have cover : ∀ r y z, r ∈ₘ X → edge G r y → edge f y z → z ∈ₘ V :=
    fun _ _ _ r u l => m _ ((g' _).mpr ⟨_,(back_read j b u).mp r,l⟩)
  obtain ⟨i,Y,y',ki,⟨A,B',core',pre',diff⟩,w',cost⟩ :=
    rest_small v j t (h.law.1.pair e).1 h a.toBinaryChart o cover pδ dδ
  obtain ⟨_,_,sb⟩ := core'.band
  obtain ⟨x',g''⟩ := h.law.1.get (pull_borel v j t (sb.borel ki) pre')
  have upper := cover_budget h d v j t a ad ki core' pre' g'' o (q:=s) f'
  exact leftover h e g'' diff w' upper cost (price_down l r' bd)

theorem Twice.empty (u : IU845.UnitCut ωₘ x) (e : Twice x y) (v : IU845.EmptySet y) :
    IU845.EmptySet x := by
  intro z a
  obtain ⟨q,rfl,_⟩ := frac822 (u.1 _ a)
  have r : (0 : Price M)+0 ≤ q := by rw [zero_add]; exact q.nonneg
  exact v _ (e 0 (price_down u a r))

