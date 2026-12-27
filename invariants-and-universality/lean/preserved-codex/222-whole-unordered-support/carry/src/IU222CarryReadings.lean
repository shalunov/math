import IU222CellTransport
open IU16410 IU823FO IU821FO IU221FO Classical
noncomputable section
namespace IU222FO.Decode
open IU222FO.Dyadic IU223FO.Slice IU823FO.Machine IU222FO.CertifiedRecoding
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 5600


variable {G : M.obj} {x C E : Real M} {f : Fn M} {T : N M → Real M → N M}
    {n k a b d j : N M}

theorem child_cell (P : Real M → Prop) (X Y : Real M → Real M)
    (s : Real M) (b d j v : N M) :
    (fun r => Cell P X Y (Cyl s (baseAt b d j)) v r ∧
      digitTest X (digitQuery b d j (digitWord b d j s)) r) =
    Cell P X Y (Cyl s (baseAt b d (S j))) v := by
  funext r; apply propext
  constructor
  · rintro ⟨⟨e,l,m⟩,z⟩
    exact ⟨e,(cylinder_agreement _ _ _).mpr ((digit_test_iff X s r b d j l).mp z),m⟩
  intro h
  have v := agreeCyl h.2.1
  have l := (cylinder_agreement _ _ _).mpr (v.mono (base_mono b d (.inr (next j))))
  exact ⟨⟨h.1,l,h.2.2⟩,(digit_test_iff X s r b d j l).mpr v⟩

theorem forecast_transport (ad : AD M) (o : Obstruction x n G C E) (h : Chart k f)
    (l : n ≤ pow k) (t : Indices M T)
    (p : AtLevel (act a) (baseAt b d j)) (q : AtLevel (act a) (baseAt b d (S j)))
    (s : Real M) (v m z : N M) :
    let P := Domain k f n E
    let X := residual k
    let Y := observe k f (received G T)
    let Z := observe k f (shifted G n a T)
    let F := fun Y s => forecast P X Y (digitTest X (digitQuery b d j (digitWord b d j s)))
      (Cyl s (baseAt b d j)) v m z
    F Z s ↔ F Y (act a s) := by
  intro P X Y Z F
  have c := tagged_change o h t a
  have g (w) : Region M (Cell P X Y w v) :=
    fun r => cellDef c.domain c.input c.left (Num.const _) (Num.const _) r
  have u (w) : Region M (Cell P X Z w v) :=
    fun r => cellDef c.domain c.input c.right (Num.const _) (Num.const _) r
  unfold F forecast
  rw [child_cell,child_cell]
  exact ratio_transport (u _) (u _) (g _) (g _) (cell_transport ad o h l t _ _ q _ _)
    (cell_transport ad o h l t _ _ p _ _) _ _

def BranchCut (P : Real M → Prop) (X Y : Real M → Real M) (b d j : N M)
    (r s : Real M) := Reading P X Y (digitTest X) (digitQuery b d j (digitWord b d j s))
      (Cyl s (baseAt b d j)) r

/-- Exact comparison of the posterior digit cuts after moving both the
history and its candidate extension. There is no independence premise
on the matched label, and the input action may have carries. -/
theorem transported_reading (ad : AD M) (o : Obstruction x n G C E) (h : Chart k f)
    (l : n ≤ pow k) (t : Indices M T)
    (p : AtLevel (act a) (baseAt b d j)) (q : AtLevel (act a) (baseAt b d (S j)))
    (r s : Real M) (v : Domain k f n E r) :
    let P := Domain k f n E
    let X := residual k
    let Y := observe k f (received G T)
    let Z := observe k f (shifted G n a T)
    BranchCut P X Z b d j r s =
      BranchCut P X Y b d j (lifted k f G n a r) (act a s) := by
  intro P X Y Z
  have e : Z r = Y (lifted k f G n a r) := observed_lift o h l T a r v
  funext u w; apply propext
  unfold BranchCut Reading Prob EventuallyAbove
  rw [e]
  constructor
  · rintro ⟨m,z,i,g,c⟩
    exact ⟨m,z,i,g,fun j y => (forecast_transport ad o h l t p q s _ _ _).mp (c j y)⟩
  rintro ⟨m,z,i,g,c⟩
  exact ⟨m,z,i,g,fun j y => (forecast_transport ad o h l t p q s _ _ _).mpr (c j y)⟩

end IU222FO.Decode
