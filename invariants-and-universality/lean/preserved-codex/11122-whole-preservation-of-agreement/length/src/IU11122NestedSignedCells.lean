import IU11122LatticeRefinement

set_option maxHeartbeats 16000000
set_option maxRecDepth 5200
open IU16410 IU16410.ZFCModel IU16410.CohenRealization
open IU11121.Forcing IU11121.Extension IU11121.ProductSpace
namespace IU11122
open IU11121
noncomputable section
variable {V : ZFCModel.{0}} {i j k x y b c u v w a d e f g p q r t s n l h o z μ ν η : V.obj}
variable {S X Y Z U H Q T R P J W I : V.obj}
variable {A B C D E F G K L M N₀ : N V}
variable {A₀ A₁ B₀ B₁ C₀ C₁ D₀ D₁ I₀ J₀ H₀ K₀ : N V}

theorem mesh_multiple (dy : Dyadic V d) (le : I₀ ≤ J₀) :
    ∃ k : N V, dy.width J₀ = dy.width I₀ * k := by
  obtain ⟨z,rfl⟩ := gap le
  let P := fun n => ∃ j w k, NatAdd V.toSets I₀.val n j ∧ V.atPair d j w ∧
    V.mem k V.omega ∧ NatMul V.toSets (dy.width I₀).val k w
  have read (i : N V) : P i.val ↔ ∃ k : N V, dy.width (I₀+i) = dy.width I₀ * k := by
    constructor
    · rintro ⟨j,w,k,ad,ed,mk,mul⟩
      obtain rfl := add_iff.mp ad
      refine ⟨⟨k,mk⟩,N.ext ?_⟩
      exact (map_at dy.map ed).trans ((mul_iff (A := dy.width I₀) (B := ⟨k,mk⟩)).mp mul)
    rintro ⟨k,eq⟩
    exact ⟨_,_,_,plus_spec _ _,(dy.map.2 _ (I₀+i).num).2,k.num,
      mul_iff.mpr (congrArg N.val eq)⟩
  have ind := V.induct (push I₀.val (push d (V.env (dy.width I₀).val)))
    (fun z => ∃ j w k, NatAdd V.toSets (z 1) (z 0) j ∧ V.atPair (z 2) j w ∧
      V.mem k V.omega ∧ NatMul V.toSets (z 3) k w)
    (by repeat' first | apply codeNatAdd | apply codeNatMul | apply D.atPair | apply D.both | apply D.some | apply liftatom | apply tIndex | apply tOmega)
  have all : ∀ n, V.mem n V.omega → P n := by
    apply ind
    · exact (read 0).mpr ⟨1,by rw [add_zero,mul_one]⟩
    intro n mn ih
    let i : N V := ⟨n,mn⟩
    obtain ⟨k,eq⟩ := (read i).mp ih
    have h := (read (i+1)).mpr ⟨k+k,by rw [← add_assoc,dy.step,eq,mul_add]⟩
    rw [next_val] at h
    exact h
  exact (read z).mp (all _ z.num)

def BoxCell (B D A : N V) (l r : V.obj) :=
  A < B*D+B*D ∧ BoxTick B D A l ∧ BoxTick B D (A+1) r

theorem meeting_cross (cy : SignedCut V y) (hd : 0 < D) (hg : 0 < G)
    (a : BoxCell B D A l r) (b : BoxCell B G E p q)
    (m : HalfHit V l r y) (n : HalfHit V p q y) : A*G < (E+1)*D := by
  have sq := tick_signed hg b.2.2
  exact (box_tick_lt hd hg a.2.1 b.2.2).mp
    (lessQ_iff.mpr ⟨tick_signed hd a.2.1,sq,signed_cross cy m.1 sq n.2⟩)

theorem equal_cell_indices (cy : SignedCut V y) (hd : 0 < D)
    (a : BoxCell B D A l r) (b : BoxCell B D E p q)
    (m : HalfHit V l r y) (n : HalfHit V p q y) : A=E := by
  have le : A < E+1 := (times_iff hd).mp (meeting_cross cy hd hd a b m n)
  have ge : E < A+1 := (times_iff hd).mp (meeting_cross cy hd hd b a n m)
  exact le_antisymm (le_of_not_gt fun h => le.not_ge (step_le.mpr h))
    (le_of_not_gt fun h => ge.not_ge (step_le.mpr h))

/-- Every cell which meets a cell of a coarser or equal level lies
entirely in that cell on the signed-cut carrier. -/
theorem nested_meeting (cy : SignedCut V y) (hd : 0 < D) (hg : 0 < G)
    (mult : G = D*K) (a : BoxCell B D A l r) (b : BoxCell B G E p q)
    (m : HalfHit V l r y) (n : HalfHit V p q y)
    (cx : SignedCut V x) (h : HalfHit V p q x) : HalfHit V l r x := by
  have low := meeting_cross cy hd hg a b m n
  have high := meeting_cross cy hg hd b a n m
  have scale (i : N V) : i*G=i*K*D := by rw [mult]; ring
  rw [scale] at low high
  have left : A*K ≤ E :=
    le_of_not_gt (fun z => ((times_iff hd).mp low).not_ge (step_le.mpr z))
  have right : E+1 ≤ (A+1)*K := step_le.mpr ((times_iff hd).mp high)
  constructor
  · apply tick_down cx (tick_signed hd a.2.1) (tick_signed hg b.2.1) _ h.1
    rw [box_tick_lt hg hd b.2.1 a.2.1,scale]
    exact not_lt.mpr (mul_le_mul_of_nonneg_right left hd.le)
  intro xr
  apply h.2
  apply tick_down cx (tick_signed hg b.2.2) (tick_signed hd a.2.2) _ xr
  rw [box_tick_lt hd hg a.2.2 b.2.2,scale]
  exact not_lt.mpr (mul_le_mul_of_nonneg_right right hd.le)

end
end IU11122
