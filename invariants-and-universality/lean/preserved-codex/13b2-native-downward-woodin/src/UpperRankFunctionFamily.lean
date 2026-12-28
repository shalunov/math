import UpperRankSmallTransitive

set_option autoImplicit false
set_option warningAsError true

namespace IU13B2.Dyadic.InternalTree.Loom.RankSets
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2 IU13B1.Large

variable {M : ZFCModel.{0}} {κ H I D A : M.obj}
variable (h : Inaccessible M κ) (v : levels M κ H)
include h v

/-- A modeled family of bounded function domains has one common rank
bound for the complete stocks of all its functions into a bounded
range. Both the common carrier and the actual stock-family graph belong
to the same rank segment. No external finiteness is used. -/
theorem actual_rank_function_family
    (ir : M.mem I (M.app H κ)) (ar : M.mem A (M.app H κ))
    (dm : M.Map D I (M.app H κ)) :
    ∃ K F, M.mem K (M.app H κ) ∧ M.mem F (M.app H κ) ∧ M.Map F I (M.power K) ∧
      ∀ i, M.mem i I → ∀ f, (M.mem f (M.app F i) ↔ M.Map f (M.app D i) A) := by
  obtain ⟨C,cr,ce⟩ := rank_image_closed h v ir dm
  let U := M.sUnion C
  have ur : M.mem U (M.app H κ) := rank_union_mem h v cr
  obtain ⟨P,prod⟩ := M.cartesian U A
  have pr : M.mem P (M.app H κ) := limit_rank_product_object h v ur ar prod
  let K := M.power P
  have kr : M.mem K (M.app H κ) := rank_power_mem h v pr
  have bound (i : M.obj) (hi : M.mem i I) (f : M.obj) (fm : M.Map f (M.app D i) A) :
      M.mem f K := by
    have di : M.mem (M.app D i) C := (ce _).mpr ⟨i,hi,(dm.2 _ hi).2⟩
    apply (M.laws.power_spec _ _).mpr
    intro p hp
    obtain ⟨x,hx,eq⟩ := fm.1 _ hp
    exact (prod _).mpr ⟨x,_,(M.laws.union_spec _ _).mpr ⟨_,di,hx⟩,(fm.2 _ hx).1,eq⟩
  obtain ⟨_,r⟩ := M.relate I (M.power K) (push D (push A (M.env K)))
    (fun t => ∃ d, M.atPair (t 2) (t 0) d ∧ ∀ f,
      (M.mem f (t 1) ↔ M.mem f (t 4) ∧ M.Map f d (t 3))) (by sets16410)
  change M.Rel I (M.power K) _ (fun i F => ∃ d, M.atPair D i d ∧ ∀ f,
    (M.mem f F ↔ M.mem f K ∧ M.Map f d A)) at r
  obtain ⟨F,fm,rf⟩ := select r (fun i hi => by
    obtain ⟨G,gr⟩ := M.cut K (push (M.app D i) (M.env A))
      (fun t => M.Map (t 0) (t 1) (t 2)) (by sets16410)
    change ∀ f, M.mem f G ↔ M.mem f K ∧ M.Map f (M.app D i) A at gr
    exact ⟨G,(M.laws.power_spec _ _).mpr (fun _ gf => (gr _).mp gf |>.1),
      _,(dm.2 _ hi).2,gr⟩)
  refine ⟨K,F,kr,rank_map_mem h v ir (rank_power_mem h v kr) fm,fm,?_⟩
  intro i hi f
  obtain ⟨d,p,reads⟩ := rf _ hi
  rw [←map_at dm p] at reads
  exact (reads _).trans ⟨And.right,fun g => ⟨bound _ hi _ g,g⟩⟩


/-- When the domain stock is already a set of distinct original domains,
the family is keyed by the domain itself; repetitions in a former length
roster are irrelevant. This is the direct finite-extender input grade. -/
theorem actual_rank_distinct_function_stocks
    (ir : M.mem I (M.app H κ)) (ar : M.mem A (M.app H κ))
    (inside : M.sub I (M.app H κ)) :
    ∃ K F, M.mem K (M.app H κ) ∧ M.mem F (M.app H κ) ∧ M.Map F I (M.power K) ∧
      ∀ d, M.mem d I → ∀ f, (M.mem f (M.app F d) ↔ M.Map f d A) := by
  obtain ⟨_,r⟩ := M.relate I (M.app H κ) (M.env I) (fun t => t 0 = t 1) (by sets16410)
  change M.Rel I (M.app H κ) _ (fun x y => x = y) at r
  obtain ⟨_,m,eq⟩ := select r (fun x hx => ⟨x,inside _ hx,rfl⟩)
  obtain ⟨K,F,kr,fr,fm,read⟩ := actual_rank_function_family h v ir ar m
  exact ⟨K,F,kr,fr,fm,fun d hi f => by
    have rd := read _ hi f
    rwa [←eq _ hi] at rd⟩

end IU13B2.Dyadic.InternalTree.Loom.RankSets
