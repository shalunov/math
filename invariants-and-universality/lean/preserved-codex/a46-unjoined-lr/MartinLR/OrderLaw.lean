import MartinLR.Simplex
open IU16410 IU823FO IU821FO IU8111 IU8114 RR.Internal
noncomputable section
namespace MartinLR.Distribution
open Classical Computes RR.Internal.Chart RR.Internal.Consumer
open FirstJump.Internal.Shifted (Refines present)
open RR.Internal.Listing RR.Internal.Listing.Lottery RR.Internal.Listing.Lottery.Shift
open RR.Internal.Listing.Lottery.Shift.Energy
open FirstJump.Majorants.Internal
universe u
variable {M : Model.{u}} {b B m r s t v x y E : Real M} {d e g i j n q w k l p : N M}
variable {Γ : Type u} {C : Ctx M Γ} {X Y Z U : Γ → Real M} {I J K : Γ → N M}
variable {f a : Fn M}
set_option maxHeartbeats 3100000
set_option maxRecDepth 5100
open RR.Internal.Cubical RR.Internal.Rounding
open FirstJump.Internal.Shifted (BiRegion bracketTable cutAt cutAt_spec brackets_recovered)

variable {T : Γ → Fn M}

theorem simplexD (v : FnV C T) : D C (fun z => Simplex (T z)) := by
  apply D.allN; apply D.allR; apply D.allN; apply D.allN; apply D.allN
  let d := (Num.norm (V.last C)).up.up.up.up
  let x := (RV.view (V.last C.up)).up.up.up
  let k := (Num.norm (V.last C.up.up)).up.up
  let p := (Num.norm (V.last C.up.up.up)).up
  let l := Num.norm (V.last C.up.up.up.up)
  let i := Num.norm (V.last C.up.up.up.up.up)
  let j := (d.up.cp i).cp (cylD x.up k.up)
  apply Num.le _ (stretchD (Num.const 1) p)
  apply sigmaD (F:=fun z => floor (T z.1.1.1.1.1) (asN M z.1.1.1.1.2)
    (view M z.1.1.1.2) (asN M z.1.1.2) (asN M z.1.2)) l
  exact (v.up.up.up.up.up.up.call (j.cp p.up)).lo

def Law (E b B : Real M) :=
  ∃ w : M.obj, Family E levelZero b (val M w) ∧ Simplex (val M w) ∧
    Chart.record (val M w) = B

theorem lawD (E : Real M) : BiRegion M (Law E) := by
  intro Γ C X Y x y
  let f := FnV.rd (V.last C)
  exact D.ex ((familyD E (zeroInside M) x.up f).and ((simplexD f).and
    (Representation.eqD (chartD f) y.up)))

theorem law_coordinates (E b B : Real M) (v : Law E b B) : Coordinates B := by
  obtain ⟨_,u,_,rfl⟩ := v
  exact coordinates u.valid

theorem Encodes.nonempty (a : Encodes E) (b : Real M) : ∃ B, Law E b B := by
  obtain ⟨g,v,_⟩ := cube_fixed_point (operator_inside E b) (operator_total E b)
  obtain ⟨w,rfl⟩ := v.1.inside.repr
  exact ⟨_,w,fixed_family (budget_of_trim (trimmed E)) v,a.simplex v,rfl⟩

theorem floor_cut (v : Brackets f) (y : Cube f) (i p : N M) :
    lo (bracketTable (Chart.record f) (cp i p)) ≤ lo (f (cp i p)) := by
  simp only [bracketTable,lo_cp,hi_cp]
  rcases (cutAt_spec v y i p).1 with z|u
  · rw [z]; exact zle _
  apply (total _ _).resolve_right
  intro h
  apply (upper_iff v _ _ _).mp _ u
  intro q
  exact ll (v.coherent i q p) (stretch_mono _ (ll (v.narrow _ _) (Sle.mpr h)))

theorem Law.canonical (w : Law E b B) :
    Family E levelZero b (bracketTable B) ∧ Simplex (bracketTable B) ∧
      Chart.record (bracketTable B) = B := by
  obtain ⟨a,u,v,rfl⟩ := w
  obtain ⟨p,q,k⟩ := brackets_recovered u.valid u.cube
  refine ⟨family_closed _ _ b _ p q ?_,?_,k⟩
  · intro n
    refine ⟨b,_,u,fun _ _ => rfl,?_⟩
    rw [k]; exact fun _ _ => id
  intro d x i n l
  apply ll _ (v d x i n l)
  exact sigma_mono (floor_inside p.inside d x i n) (floor_inside u.valid.inside d x i n)
    (fun _ _ => floor_cut u.valid u.cube _ n)

end MartinLR.Distribution
