import IUPrintedArrowStackPaletteStock
import IUPrintedArrowPlacementSequenceStock

universe u v
namespace InvariantsUniversality.Chapter4.Interval.DegreeOrdinal
open Ordinal Order Set Function
open scoped Classical
noncomputable section
set_option maxHeartbeats 5200000
variable {C : Type v}

theorem arrowStackHeight_append (P Q : List (Ordinal.{u}×C)) :
    arrowStackHeight (P++Q)=arrowStackHeight P+arrowStackHeight Q := by
  rw [arrowStackHeight_eq,arrowStackHeight_eq,arrowStackHeight_eq,List.map_append,sums_append]

theorem arrowStackColor_offset (P Q : List (Ordinal.{u}×C))
    (r : Rank (arrowStackHeight (P++Q))) (x : Rank (arrowStackHeight Q))
    (h : r.1=arrowStackHeight P+x.1) : arrowStackColor (P++Q) r=arrowStackColor Q x := by
  induction P with
  | nil =>
    have he : r=x := Subtype.ext (by simpa [arrowStackHeight] using h)
    rw [he]
    rfl
  | cons d P ih =>
    obtain ⟨e,s⟩ := d
    let w := (ω : Ordinal.{u})^e
    have hval : r.1=w+(arrowStackHeight P+x.1) := by
      rwa [show arrowStackHeight ((e,s)::P)=w+arrowStackHeight P from rfl,add_assoc] at h
    have hle : w≤r.1 := hval ▸ (show w≤w+(arrowStackHeight P+x.1) from le_self_add)
    let y := rankAppendCutoff w (arrowStackHeight (P++Q)) r hle
    have hy : y.1=arrowStackHeight P+x.1 := by
      change r.1-w=_
      rw [hval,Ordinal.add_sub_cancel]
    have hr : r=rankAppendRight w (arrowStackHeight (P++Q)) y :=
      (rankAppendCutoff_read hle).symm
    exact (congrArg (arrowStackColor ((e,s)::(P++Q))) hr).trans
      ((arrowStackColor_right (P++Q) e s y).trans (ih y hy))

theorem arrowBlocks_append [DecidableEq C] (P Q : List (Ordinal.{u}×C)) (s : C) :
    arrowBlocks (P++Q) s=arrowBlocks P s++arrowBlocks Q s := by
  simp [arrowBlocks]

def arrowColorCycle (p : ℕ) (d : Ordinal.{u}) : List (Fin p) :=
  if d=0 then List.finRange p else (List.finRange p).reverse

def arrowExpandColored (p : ℕ) (E : List Ordinal.{u}) : List (Ordinal.{u}×Fin p) :=
  E.flatMap (fun d=>(arrowColorCycle p d).map (fun s=>(d,s)))

theorem arrowColorCycle_length (p : ℕ) (d : Ordinal.{u}) : (arrowColorCycle p d).length=p := by
  unfold arrowColorCycle
  split <;> simp

theorem arrowColorCycle_count (p : ℕ) (d : Ordinal.{u}) (s : Fin p) : (arrowColorCycle p d).count s=1 := by
  have h : s∈List.finRange p := by simp
  have hn : (List.finRange p).Nodup := List.nodup_finRange p
  have key := (List.nodup_iff_count_le_one.mp hn) s
  have pos := List.count_pos_iff.mpr h
  unfold arrowColorCycle
  split
  · omega
  · rw [List.count_reverse]
    omega

theorem arrowExpandColored_map (p : ℕ) (E : List Ordinal.{u}) :
    (arrowExpandColored p E).map Prod.fst=arrowRepeat p E := by
  induction E with
  | nil=>rfl
  | cons d E ih =>
    have one (Q : List (Fin p)) : Q.map (fun _=>d)=List.replicate Q.length d := by
      induction Q with
      | nil=>rfl
      | cons s Q ih=>simp [ih,List.replicate_succ]
    change ((List.map (fun t=>(d,t)) (arrowColorCycle p d))++arrowExpandColored p E).map Prod.fst=
      List.replicate p d++arrowRepeat p E
    rw [List.map_append,List.map_map,ih]
    change List.map (fun _=>d) (arrowColorCycle p d)++arrowRepeat p E=_
    rw [one,arrowColorCycle_length]

theorem arrowExpandColored_blocks (p : ℕ) (E : List Ordinal.{u}) (s : Fin p) :
    arrowBlocks (arrowExpandColored p E) s=E := by
  induction E with
  | nil=>rfl
  | cons d E ih =>
    have one (Q : List (Fin p)) :
        arrowBlocks (Q.map (fun t=>(d,t))) s=List.replicate (Q.count s) d := by
      induction Q with
      | nil=>rfl
      | cons t Q ih =>
        by_cases h : t=s
        · subst t
          simpa [arrowBlocks_cons,List.count_cons,List.replicate_succ] using congrArg (List.cons d) ih
        · simpa [arrowBlocks_cons,List.count_cons,h] using ih
    change arrowBlocks ((arrowColorCycle p d).map (fun t=>(d,t)) ++ arrowExpandColored p E) s=d::E
    rw [arrowBlocks_append,one,arrowColorCycle_count,ih]
    rfl

theorem arrowExpandColored_height (p : ℕ) (E : List Ordinal.{u}) :
    arrowStackHeight (arrowExpandColored p E)=sums (arrowRepeat p E) := by
  rw [arrowStackHeight_eq,arrowExpandColored_map]

/-- A concrete p-coloring of the ordinal p⊙b so that every fiber
has order type exactly b, read by actual ascending block slots. -/
theorem arrowNaturalMultiple_partition (p : ℕ) (b : Ordinal.{u}) :
    ∃ f : Rank (arrowNaturalMultiple p b)→Fin p, ∀ s,
      ∃ g : Rank b↪o Rank (arrowNaturalMultiple p b),∀ r,f r=s↔r∈range g := by
  let P := arrowExpandColored p (arrowCanon b)
  have hP : arrowStackHeight P=arrowNaturalMultiple p b := arrowExpandColored_height _ _
  let g := arrowRankCast hP.symm
  refine ⟨arrowStackColor P ∘ g,fun s=>?_⟩
  obtain ⟨k,hk⟩ := arrowStackColor_exact P s
  have hb : sums (arrowBlocks P s)=b := by rw [show arrowBlocks P s=arrowCanon b from arrowExpandColored_blocks _ _ _,arrowCanon_sum]
  let k' : Rank b↪o Rank (arrowNaturalMultiple p b) :=
    ((arrowRankCast hb.symm).toOrderEmbedding.trans k).trans g.symm.toOrderEmbedding
  refine ⟨k',fun r=>?_⟩
  change arrowStackColor P (g r)=s ↔ r∈range k'
  rw [hk]
  constructor
  · rintro ⟨x,hx⟩
    let t := arrowRankCast hb x
    have ht : arrowRankCast hb.symm t=x := Subtype.ext (by rw [arrowRankCast_val,arrowRankCast_val])
    exact ⟨t,by change g.symm (k (arrowRankCast hb.symm t))=r; rw [ht,hx,OrderIso.symm_apply_apply]⟩
  · rintro ⟨x,rfl⟩
    refine ⟨arrowRankCast hb.symm x,?_⟩
    change k (arrowRankCast hb.symm x)=g (g.symm (k _))
    rw [OrderIso.apply_symm_apply]
    rfl

end
end InvariantsUniversality.Chapter4.Interval.DegreeOrdinal
#print axioms InvariantsUniversality.Chapter4.Interval.DegreeOrdinal.arrowNaturalMultiple_partition
