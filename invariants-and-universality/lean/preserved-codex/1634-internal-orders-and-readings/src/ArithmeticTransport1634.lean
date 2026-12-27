import GroundBalance1634

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000
noncomputable section
namespace IU1634.Internal
open IUActualGroundForcing ZFSet
universe u
variable {M : ZFSet.{u}}

open MixedBV.Ground MixedBV.Ground.Relative

/- Exact arithmetic obligations over all hereditary names. This
reduction proves neither preservation nor the missing upper bounds. -/
variable {P : InternalForcing M} {G : Set P.Conditions}
    {K J T : ZFSet.{u}}

def NoCollapse (P : InternalForcing M) (G : Set P.Conditions) (K : ZFSet.{u}) :=
  ∀ i ∈ K, ∀ σ ∈ M, HereditaryName P σ → ¬ Injects K i (val P G σ)

def RealIndex (P : InternalForcing M) (G : Set P.Conditions) (K : ZFSet.{u}) :=
  ∃ τ ∈ M, HereditaryName P τ ∧
    (∀ σ ∈ M, HereditaryName P σ → val P G σ ⊆ omega →
      ∃ i ∈ K, pair (val P G σ) i ∈ val P G τ) ∧
    (∀ x y z, pair x y ∈ val P G τ → pair x z ∈ val P G τ → y = z) ∧
    (∀ x y z, pair x z ∈ val P G τ → pair y z ∈ val P G τ → x = y)

theorem successor_iff (B : GroundZF M) (g : Generic P G) (k : Next M J K) :
    Next (extension P G) J K ↔ NoCollapse P G K := by
  refine ⟨fun h i hi σ hs hn f => h.2.1.2 i hi
    ⟨_,(mem_extension P G _).mpr ⟨σ,hs,hn,rfl⟩,f⟩,fun h => ⟨k.1,⟨k.2.1.1,?_⟩,?_⟩⟩
  · rintro i hi ⟨f,hf,a⟩
    obtain ⟨σ,hs,hn,rfl⟩ := (mem_extension P G _).mp hf
    exact h i hi σ hs hn a
  rintro i hi ⟨j,t⟩
  exact k.2.2 i hi ⟨j,t.1,fun r hr ⟨f,hf,a⟩ =>
    t.2 r hr ⟨f,stock_in_extension P g B.basic hf,a⟩⟩

theorem bank_iff (B : GroundZF M) (g : Generic P G) (hk : K ∈ M)
    (k : Bank (extension P G) K T) :
    PowerSize (extension P G) omega K ↔ RealIndex P G K := by
  let U := generic_space B g
  obtain ⟨Y,hy,b,hb,bi,_⟩ := k
  have km := stock_in_extension P g B.basic hk
  constructor
  · rintro ⟨Y',_,p,f,hf,h,_⟩
    obtain ⟨τ,ht,hn,rfl⟩ := (mem_extension P G _).mp hf
    refine ⟨τ,ht,hn,?_,fun _ _ _ => func_single h.1,h.2⟩
    intro σ hs hs' l
    have m := (mem_extension P G _).mpr ⟨σ,hs,hs',rfl⟩
    obtain ⟨i,hi,_⟩ := h.1.2 _ ((p _ m).mpr (fun _ t => l t))
    exact ⟨i,(pair_mem_prod.mp (h.1.1 hi)).2,hi⟩
  rintro ⟨τ,ht,hn,l,funct,inj⟩
  have tm := (mem_extension P G _).mpr ⟨τ,ht,hn,rfl⟩
  let f := val P G τ
  let A := ZFSet.sep (fun z => z ∈ f) (prod Y K)
  have ha : A ∈ extension P G := coded U (U.prod hy.1 km)
    (two tm km) (Test.mem input (parameter (two tm km) 0))
  refine ⟨Y,hy.1,fun z hz => (hy.2 z).trans ((and_iff_right hz).trans Iff.rfl),
    internal_balance U hy.1 km ⟨A,ha,⟨fun _ h => (mem_sep.mp h).1,?_⟩,?_⟩ ⟨b,hb,bi⟩⟩
  · intro z hz
    obtain ⟨hz',sub⟩ := (hy.2 z).mp hz
    obtain ⟨σ,hs,h',e⟩ := (mem_extension P G _).mp hz'
    subst z
    obtain ⟨i,hi,t⟩ := l σ hs h' sub
    exact ⟨i,mem_sep.mpr ⟨pair_mem_prod.mpr ⟨hz,hi⟩,t⟩,
      fun j hj => funct _ _ _ (mem_sep.mp hj).2 t⟩
  exact fun _ _ _ u v => inj _ _ _ (mem_sep.mp u).2 (mem_sep.mp v).2

theorem first_arithmetic {l a b c t} (B : Ground M l) (v : Levels M l a b c t)
    (D : FirstStages M a c t) {G : Set D.full.Conditions} (g : Generic D.full G) :
    let N := extension D.full G
    (Next N omega a ∧ Next N a b ∧ Next N b c ∧ PowerSize N omega c) ↔
      (NoCollapse D.full G a ∧ NoCollapse D.full G b ∧
        NoCollapse D.full G c ∧ RealIndex D.full G c) := by
  exact and_congr (successor_iff B.axioms g v.first.2.1)
    (and_congr (successor_iff B.axioms g v.second.2.1)
      (and_congr (successor_iff B.axioms g v.third.2.1)
        (bank_iff B.axioms g v.third.1 (D.bank g))))


end IU1634.Internal
