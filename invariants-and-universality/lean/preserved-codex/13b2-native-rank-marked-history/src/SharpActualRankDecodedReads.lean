import SharpActualRankCodeDecoder
import SharpDecodedDefUnique

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 11000000

open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2 IU13B1.Large
namespace IU13B2.Dyadic.InternalTree.Loom
variable {M : ZFCModel.{0}} {κ H : M.obj}
variable (h : Inaccessible M κ) (v : levels M κ H)
local notation "V" => rankModel h v
local notation "D" => M.app H κ

/-- Export the exact graph stock already present in the rank model,
without replacing that original set or assuming a standard ω. -/
theorem sharp_actual_rank_map_space_read (X Y S : (V).obj)
    (stock : ∀ f : (V).obj, (V).mem f S ↔ (V).Map f X Y) :
    ∀ f, M.mem f S.val ↔ M.Map f X.val Y.val := by
  intro f
  constructor
  · intro hf
    let f' : (V).obj := ⟨f,sharp_actual_rank_member h v S hf⟩
    exact (RankSets.map_iff h v f' X Y).mp ((stock f').mp hf)
  · intro fm
    let f' : (V).obj := ⟨f,rank_map_mem h v X.property Y.property fm⟩
    exact (stock f').mpr ((RankSets.map_iff h v f' X Y).mpr fm)

theorem sharp_actual_rank_decoded_atoms (EL ER ML MR A Par c g : (V).obj) :
    sharpAtomic V EL ER ML MR A Par c g ↔
      sharpAtomic M EL.val ER.val ML.val MR.val A.val Par.val c.val g.val := by
  unfold sharpAtomic
  constructor
  · rintro (⟨i,j,x,ei,ej,gx,gy⟩|⟨i,j,x,y,mi,mj,gx,gy,xy⟩|⟨i,x,ai,gx,xP⟩)
    · exact .inl ⟨i.val,j.val,x.val,ei,ej,gx,gy⟩
    · exact .inr (.inl ⟨i.val,j.val,x.val,y.val,mi,mj,gx,gy,xy⟩)
    · exact .inr (.inr ⟨i.val,x.val,ai,gx,xP⟩)
  · rintro (⟨i,j,x,ei,ej,gx,gy⟩|⟨i,j,x,y,mi,mj,gx,gy,xy⟩|⟨i,x,ai,gx,xP⟩)
    · let i' : (V).obj := ⟨i,RankSets.pair_range_in h v EL ei⟩
      let j' : (V).obj := ⟨j,RankSets.pair_range_in h v ER ej⟩
      let x' : (V).obj := ⟨x,RankSets.pair_range_in h v g gx⟩
      exact .inl ⟨i',j',x',ei,ej,gx,gy⟩
    · let i' : (V).obj := ⟨i,RankSets.pair_range_in h v ML mi⟩
      let j' : (V).obj := ⟨j,RankSets.pair_range_in h v MR mj⟩
      let x' : (V).obj := ⟨x,RankSets.pair_range_in h v g gx⟩
      let y' : (V).obj := ⟨y,RankSets.pair_range_in h v g gy⟩
      exact .inr (.inl ⟨i',j',x',y',mi,mj,gx,gy,xy⟩)
    · let i' : (V).obj := ⟨i,RankSets.pair_range_in h v A ai⟩
      let x' : (V).obj := ⟨x,RankSets.pair_range_in h v g gx⟩
      exact .inr (.inr ⟨i',x',ai,gx,xP⟩)

theorem sharp_actual_rank_assignment_push (g f x : (V).obj) :
    sharpAssignmentPush V g f x ↔ sharpAssignmentPush M g.val f.val x.val := by
  constructor
  · intro p
    refine ⟨p.1,?_⟩
    rintro n _ y nm rfl gy
    let n' : (V).obj := ⟨n,sharp_actual_rank_member h v (V).omega nm⟩
    let y' : (V).obj := ⟨y,RankSets.pair_range_in h v g gy⟩
    exact p.2 n' ((V).succ n') y' nm rfl gy
  · intro p
    refine ⟨p.1,?_⟩
    intro n m y nm eq gy
    exact p.2 n.val m.val y.val nm (congrArg Subtype.val eq) gy

/-- The entire actual finite-rank descent witness stays genuine on
all old internal child edges, interpreted in the ambient model. -/
theorem sharp_actual_rank_decoded_children (A K L R H' : (V).obj)
    (rk : (V).Map K A (V).omega) (kids : sharpChildren V A K L R H') :
    sharpChildren M A.val K.val L.val R.val H'.val := by
  have mr := (RankSets.map_iff h v K A (V).omega).mp rk
  have read (x : (V).obj) (hx : (V).mem x A) :
      ((V).app K x).val = M.app K.val x.val :=
    (map_at mr (rk.2 x hx).2).symm
  intro p q hp e
  have qD : M.mem q D := by
    rcases e with el|er|eh
    · exact RankSets.pair_range_in h v L el
    · exact RankSets.pair_range_in h v R er
    · exact RankSets.pair_range_in h v H' eh
  let p' : (V).obj := ⟨p,sharp_actual_rank_member h v A hp⟩
  let q' : (V).obj := ⟨q,qD⟩
  have w := kids p' q' hp e
  have ed : M.mem ((V).app K q').val ((V).app K p').val := w.2
  rw [read q' w.1,read p' hp] at ed
  exact ⟨w.1,ed⟩

/-- Any ordered fibre represented by an old graph has no new
ambient output, even for entries indexed by old node/point pairs. -/
theorem sharp_actual_rank_column_exists (Entry S i x : (V).obj) :
    (∃ d : (V).obj, (V).atPair Entry ((V).ordered i x) d ∧ (V).mem d S) ↔
      ∃ d, M.atPair Entry.val (M.ordered i.val x.val) d ∧ M.mem d S.val := by
  constructor
  · rintro ⟨d,ed,ds⟩
    exact ⟨d.val,ed,ds⟩
  · rintro ⟨d,ed,ds⟩
    let d' : (V).obj := ⟨d,RankSets.pair_range_in h v Entry ed⟩
    exact ⟨d',ed,ds⟩

end IU13B2.Dyadic.InternalTree.Loom
