module
public import CharbonnelCellLifts14
@[expose] public section
noncomputable section
open Set Filter Topology
namespace EAC.ResultI.Count.HP.Local.Real14.Pfaff.Charbonnel.Cell14
variable {P:Family} {n:ℕ}

theorem zero_partition (H:Ops P):PartitionAt P 0 := by
  intro J inst X hX
  let A:Set (Space 0):=univ
  apply Atlas.one (openChart A (H.full 0) isOpen_univ isPreconnected_univ) (by simp [Chart.carrier,openChart,A])
  intro j
  by_cases hit:(X j).Nonempty
  · obtain ⟨w,hw⟩:=hit
    left;intro v _;exact Subsingleton.elim w v ▸ hw
  right;rw [not_nonempty_iff_eq_empty.mp hit];exact disjoint_empty _

theorem partition_succ (H:Ops P) (v:VerticalStep P n) (ih:∀k,k≤n→PartitionAt P k):
    PartitionAt P (n+1) := by
  classical
  intro J inst X hx
  obtain ⟨k,B,pos,split⟩:=v J X hx
  obtain ⟨l,A,eq,mh⟩:=ih n le_rfl _ B pos
  apply Atlas.collect (fun i=>cyl (A i).carrier)
  · ext z;constructor
    · intro _
      have hz:Fin.tail z∈⋃i,(A i).carrier:=eq ▸ mem_univ _
      obtain ⟨i,hi⟩:=mem_iUnion.mp hz
      exact mem_iUnion.mpr ⟨i,hi⟩
    exact fun _=>mem_univ _
  intro i;by_cases full:(A i).dim=n
  · have op:=(A i).open_full full
    have co:=(A i).carrier_con
    exact refine_open_cylinder H op co X hx (split _ (A i).pos op co (mh i)) (ih n le_rfl)
  have lt:(A i).dim<n:=lt_of_le_of_ne (A i).le full
  let C:=(A i).cylinder H
  have cp:C.dim≤n:=lt
  rw [←(A i).cyl_carrier H]
  exact refine_chart H C (by omega) (ih C.dim cp) X hx

/-- In all finite dimensions one obtains compatible positive coordinate charts;
induction handles all lower-dimensional cylinders via their free coordinates.
This is a global, finite statement, not merely a conclusion on dense open bases. -/
theorem global_partition (H:Ops P) (v:∀n,VerticalStep P n) (n:ℕ):PartitionAt P n := by
  induction n using Nat.strong_induction_on with
  | h n ih=>
    cases n with
    | zero=>exact zero_partition H
    | succ n=>exact partition_succ H (v n) (fun k hk=>ih k (Nat.lt_succ_of_le hk))

theorem complement_of_partition (H:Ops P) (hp:PartitionAt P n) {S:Set (Space n)} (hS:P _ S):P _ Sᶜ := by
  classical
  obtain ⟨k,A,eq,hit⟩:=hp Unit (fun _=>S) (fun _=>hS)
  let G:={i:Fin k//Disjoint (A i).carrier S}
  have union:Sᶜ=⋃i:G,(A i.1).carrier := by
    ext z;constructor
    · intro hz;have all:z∈⋃i,(A i).carrier:=eq ▸ mem_univ _
      obtain ⟨i,hi⟩:=mem_iUnion.mp all
      have good:Disjoint (A i).carrier S:=(hit i ()).resolve_left (fun h=>hz (h hi))
      exact mem_iUnion.mpr ⟨⟨i,good⟩,hi⟩
    intro h;obtain ⟨i,hi⟩:=mem_iUnion.mp h
    exact fun inS=>Set.disjoint_left.mp i.2 hi inS
  rw [union];exact H.join _ (fun i=>(A i.1).pos)

/-- All ordinary complements in the same positive class; no assumption of
Boolean closure, prior definable choice, or definable connected components. -/
theorem global_complement (H:Ops P) (v:∀n,VerticalStep P n) {S:Set (Space n)} (hS:P _ S) : P _ Sᶜ :=
  complement_of_partition H (global_partition H v n) hS

end EAC.ResultI.Count.HP.Local.Real14.Pfaff.Charbonnel.Cell14
end
