import IU222SwitchCharge
open IU16410 IU823FO IU821FO IU221FO Classical
noncomputable section
namespace IU222FO.Decode
open IU222FO.Dyadic IU223FO.Slice IU823FO.Machine IU222FO.CertifiedRecoding
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 5600


namespace Switch
set_option maxHeartbeats 8000000
variable {T L : N M → Real M → N M} {f g : Fn M} {k n b d i j p q a : N M}
    {G : M.obj} {x C E r s u v w : Real M} {P Q : Real M → Prop}
    {Y Z F : Real M → Real M}

theorem cell_turn (ad : AD M) (y : Symmetry x F) (o : Obstruction x n G C E)
    (h : Chart k f) (l : n ≤ pow k) (t : Indices M T) (m : N M) (s : Real M) (j : N M) :
    let P := Domain k f n E
    let X := residual k
    let Y := observe k f (received G T)
    let Z := observe k f (nextObs G n E T F)
    SameCost (units (Cell P X Z (Cyl s m) j)) (units (Cell P X Y (Cyl (F s) m) j)) := by
  intro P X Y Z
  have c := observation_change y o h t
  let R := Cell P X Z (Cyl s m) j
  let U := Cell P X Y (Cyl (F s) m) j
  let B := turn k f G n F
  have p : Region M R := fun r => cellDef c.domain c.input c.right (Num.const _) (Num.const _) r
  have q : Region M U := fun r => cellDef c.domain c.input c.left (Num.const _) (Num.const _) r
  have iff (r) (u : active k f n E F r) : R r ↔ U (B r) := by
    have z := turn_info y o h l u
    have e : Z r = Y (B r) := turn_obs y o h l u T
    have a : X (B r) = F (X r) := z.2.1
    change (P r ∧ InCyl (X r) _ ∧ InCyl (Z r) _) ↔
      P (B r) ∧ InCyl (X (B r)) _ ∧ InCyl (Y (B r)) _
    rw [e,a,cylinder_agreement,cylinder_agreement,y.levels]
    exact and_congr ⟨fun _ => z.1.1,fun _ => u.1⟩ Iff.rfl
  refine ⟨cost_turn ad y o h l p q (fun _ v => v.1) (fun _ v u => (iff _ u).mp v),
    cost_turn ad y o h l q p (fun _ v => v.1) ?_⟩
  intro r v u
  have a := turn_info y o h l u
  apply (iff _ a.1).mpr
  exact (show B (B r) = r from a.2.2.2).symm ▸ v

theorem branch_turn (ad : AD M) (y : Symmetry x F) (o : Obstruction x n G C E)
    (h : Chart k f) (l : n ≤ pow k) (t : Indices M T) (b d j : N M)
    (z : active k f n E F r) (s : Real M) :
    let P := Domain k f n E
    let X := residual k
    let Y := observe k f (received G T)
    let Z := observe k f (nextObs G n E T F)
    BranchCut P X Z b d j r s = BranchCut P X Y b d j (turn k f G n F r) (F s) := by
  intro P X Y Z
  have c := observation_change y o h t
  have e : Z r = Y (turn k f G n F r) := turn_obs y o h l z T
  have g (v w) : Region M (Cell P X Y w v) :=
    fun r => cellDef c.domain c.input c.left (Num.const _) (Num.const _) r
  have u (v w) : Region M (Cell P X Z w v) :=
    fun r => cellDef c.domain c.input c.right (Num.const _) (Num.const _) r
  funext a p
  unfold BranchCut Reading Prob EventuallyAbove forecast
  simp only [e,child_cell]
  have eq (v m q) := propext (ratio_transport (u v _) (u v _) (g v _) (g v _)
    (cell_turn ad y o h l t (baseAt b d (S j)) s v)
    (cell_turn ad y o h l t (baseAt b d j) s v) m q)
  simp only [eq]

end Switch
end IU222FO.Decode
