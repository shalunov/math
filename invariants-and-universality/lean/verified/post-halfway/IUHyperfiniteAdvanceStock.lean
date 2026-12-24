import IUHyperfiniteProposalStock

namespace InvariantsUniversality.HyperfiniteFlips
open Set Filter Function MeasureTheory MeasurableSpace
open scoped ENNReal Topology HyperfiniteFlips
open JPCube (Cantor fairHaar)

universe u
section
variable {X : Type u} [MeasurableSpace X] [StandardBorelSpace X]
variable {F G : Setoid X} {K : Set (X × Cantor)}

theorem Stage.advance (d : DJK.PresentedRows G) (e : DJK.PresentedRows F)
    (hFG : F ≤ G) (hFB : MeasurableSet {p : X × X | F p.1 p.2})
    (hK : MeasurableSet K) (s : Stage F K) :
    ∃ t : Stage G K, StageStep K s t := by
  classical
  obtain ⟨code,hcode⟩ := exists_surjective_nat Proposal
  have hex (x : X) : ∃ n, GoodProposal d s x (code n) := by
    obtain ⟨c,h⟩ := GoodProposal.exists_of_residual d e s hK x
    obtain ⟨n,rfl⟩ := hcode c
    exact ⟨n,h⟩
  let c (x : X) := code (Nat.find (hex x))
  have hc (x : X) := Nat.find_spec (hex x)
  have hcInv {x y : X} (h : G x y) : c x = c y :=
    congrArg code (Nat.find_congr' fun {n} => GoodProposal.invariant d s h (code n))
  have hcm : Measurable (fun x => Nat.find (hex x)) :=
    measurable_find hex fun n => GoodProposal.measurableSet d s hFB hK (code n)
  have hix (x : X) : ∃ i < (d.row x).length, rowRead d i x = x :=
    (rowRelation_iff d x x).mp (G.refl x)
  let j (x : X) := Nat.find (hix x)
  have hj (x : X) : j x < (d.row x).length ∧ rowRead d (j x) x = x :=
    Nat.find_spec (hix x)
  have hjm : Measurable j := measurable_find hix fun i =>
    (measurableSet_lt measurable_const (rowLength_measurable d)).inter
      (measurableSet_eq_fun (rowRead_measurable d i) measurable_id)
  let q (x : X) := (c x).2[j x]?.getD []
  have hqm : Measurable q := (measurable_of_countable
    (fun p : ℕ × ℕ => (code p.1).2[p.2]?.getD [])).comp (hcm.prodMk hjm)
  let w (x : X) := s.word x ++ q x
  have hwm : Measurable w := (measurable_of_countable
    (fun p : Word × Word => p.1 ++ p.2)).comp (s.measurable_word.prodMk hqm)
  have hlen (x : X) : (s.word x).length < (w x).length ∧ (w x).length = (c x).1 := by
    have hh := (hc x).1 (j x) (hj x).1
    rw [(hj x).2] at hh
    change (s.word x).length < (c x).1 ∧
      (s.word x).length + (q x).length = (c x).1 at hh
    simp only [w,List.length_append]
    rw [hh.2]
    exact ⟨hh.1,rfl⟩
  have hQ {x y : X} (hxy : G x y) (i : ℕ)
      (hi : i < (d.row x).length) (hy : rowRead d i x = y) :
      (c x).2[i]?.getD [] = q y := by
    have hr : d.row x = d.row y := d.row_invariant _ _ hxy
    have hjx : j y < (d.row x).length := by rw [hr]; exact (hj y).1
    have hRead : rowRead d (j y) x = y :=
      (rowRead_eq d hxy hjx).trans (hj y).2
    have hRelated : F (rowRead d i x) (rowRead d (j y) x) :=
      hy.symm ▸ hRead.symm ▸ F.refl y
    have hv := (hc x).2.1 i hi (j y) hjx hRelated
    change (c x).2[i]?.getD [] = (c x).2[j y]?.getD [] at hv
    exact hv.trans (by simp only [q,hcInv hxy])
  have hpos (x : X) : 0 < fairHaar (residual G K w x) := by
    apply ((hc x).2.2).trans_le
    apply measure_mono
    intro z hz y hy
    obtain ⟨i,hi,hr⟩ := (rowRelation_iff d x y).mp hy
    have hv := hz i hi
    have hq := hQ hy i hi hr
    rw [hr,hq] at hv
    exact hv
  let t : Stage G K := ⟨w,hwm,fun hxy => (hlen _).2.trans
    ((congrArg Prod.fst (hcInv hxy)).trans (hlen _).2.symm),hpos⟩
  refine ⟨t,⟨fun x => (hlen x).1,fun x => ⟨q x,rfl⟩,?_⟩⟩
  intro x y h
  have hG : G x y := hFG h
  obtain ⟨i,hi,hr⟩ := (rowRelation_iff d x y).mp hG
  have hF : F (rowRead d (j x) x) (rowRead d i x) := by
    rw [(hj x).2,hr]
    exact h
  have hq' := (hc x).2.1 (j x) (hj x).1 i hi hF
  change q x = (c x).2[i]?.getD [] at hq'
  have hq := hq'.trans (hQ hG i hi hr)
  refine ⟨q x,rfl,?_⟩
  change s.word y ++ q y = s.word y ++ q x
  rw [hq]

end
#print axioms Stage.advance
end InvariantsUniversality.HyperfiniteFlips
