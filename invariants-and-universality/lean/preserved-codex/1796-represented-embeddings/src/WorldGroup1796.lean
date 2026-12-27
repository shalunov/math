import GenericLists1796

/-! The underlying group is a subtype of the actual World quotient.
A mixed representative need only belong on the generic filter. Use
WGroup.extend to lift it to a total section for evaluating identities. -/
noncomputable section
namespace IU1796.Groups
open Filter EastonBV EastonBV.Name IU1794.Extension FixedCardinal.SectionHost
open InvariantsUniversality.LeftCompletion InvariantsUniversality.ModelHistory
universe u
variable {M : Hull.{u}} {G : Generic M C.{u}} {A : WTests.{u}}

structure Local (M : Hull.{u}) (A : WTests.{u}) : Prop where
  car : Own M A.carrier
  one : Own M A.unit
  mul : ∀ x, Own M x → ∀ y, Own M y → Own M (A.prod x y)
  inv : ∀ x, Own M x → Own M (A.inv x)
  test : ∀ i, Has M i → Own M (A.U i)

theorem local_data (A : WTests.{u}) : ∀ᶠ M in club, Local M A := by
  filter_upwards [own A.carrier,own A.unit,diagonal fun x => diagonal fun y => own (A.prod x y),
    diagonal fun x => own (A.inv x),diagonalS fun i => own (A.U i)] with M a b c d e
  exact ⟨a,b,c,d,e⟩

def Points (G : Generic M C.{u}) {A : WTests.{u}} (h : Local M A) :=
  {x : World G // Belongs x (value G A.carrier h.car)}

namespace Points
variable {h : Local M A}

def val (x : Points G h) : World G := Subtype.val x
def raw (x : Points G h) : W.{u} := x.val.out.val
theorem owned (x : Points G h) : Own M x.raw := x.val.out.property
theorem recover (x : Points G h) : value G x.raw x.owned = x.val := x.val.out_eq
theorem full (x : Points G h) : In G x.raw A.carrier := by
  apply (value_mem (hx := x.owned) (hy := h.car)).mp
  rw [recover]
  exact x.property

def make (h : Local M A) (x : W.{u}) (hx : Own M x) (e : In G x A.carrier) :
    Points G h := ⟨value G x hx,e⟩

theorem raw_make (h : Local M A) (x : W.{u}) (hx : Own M x) (e : In G x A.carrier) :
    Same G (make h x hx e).raw x := Quotient.mk_out (s := relation G) ⟨x,hx⟩

theorem ext {x y : Points G h} (e : Same G x.raw y.raw) : x = y := by
  have t := (value_eq (hx := x.owned) (hy := y.owned)).mpr e
  rw [recover,recover] at t
  exact Subtype.ext t

instance : One (Points G h) := ⟨make h A.unit h.one (G.mono A.one.ge G.top)⟩
instance : Mul (Points G h) := ⟨fun x y => make h (A.prod x.raw y.raw)
  (h.mul _ x.owned _ y.owned) (G.mono (A.closed _ _) (G.meet x.full y.full))⟩
instance : Inv (Points G h) := ⟨fun x => make h (A.inv x.raw)
  (h.inv _ x.owned) (G.mono (A.iclosed _) x.full)⟩

theorem unit : Same G (1 : Points G h).raw A.unit := raw_make _ _ _ _
theorem mul (x y : Points G h) : Same G (x*y).raw (A.prod x.raw y.raw) := raw_make _ _ _ _
theorem inv (x : Points G h) : Same G (x⁻¹).raw (A.inv x.raw) := raw_make _ _ _ _

theorem mul_congr {x y : Points G h} {a b : W.{u}} (r : Same G x.raw a) (s : Same G y.raw b) :
    Same G (x*y).raw (A.prod a b) :=
  Same.trans (mul x y) (G.mono (A.cong _ _ _ _) (G.meet r s))

instance : Group (Points G h) where
  mul_assoc x y z := ext (Same.trans (mul_congr (mul x y) (reflexive G z.raw))
    (Same.trans (G.mono (A.assoc _ _ _) (G.meet (G.meet x.full y.full) z.full))
      (Same.symm (mul_congr (reflexive G x.raw) (mul y z)))))
  one_mul x := ext (Same.trans (mul_congr unit (reflexive G x.raw)) (G.mono (A.left _) x.full))
  mul_one x := ext (Same.trans (mul_congr (reflexive G x.raw) unit) (G.mono (A.right _) x.full))
  inv_mul_cancel x := ext (Same.trans (mul_congr (inv x) (reflexive G x.raw))
    (Same.trans (G.mono (A.cancel _) x.full) (Same.symm unit)))

theorem comm (p : Commuting A) (x y : Points G h) : x*y = y*x :=
  ext (Same.trans (mul _ _) (Same.trans (G.mono (p _ _) (G.meet x.full y.full))
    (Same.symm (mul _ _))))

theorem eval {ι : Type} (x : ι → Points G h) (y : ι → A.Section)
    (e : ∀ i, Same G (x i).raw (A.val (y i))) (w : GroupWord ι) :
    Same G (w.eval x).raw (A.val (w.eval y)) := by
  induction w with
  | letter i => exact e i
  | one => exact Same.trans unit (Same.symm (G.mono A.one_val G.top))
  | inv t ih =>
    exact Same.trans (inv _) (Same.trans (G.mono (A.icong _ _) ih)
      (Same.symm (G.mono (A.inv_val _) G.top)))
  | mul t s ih th =>
    exact Same.trans (mul_congr ih th) (Same.symm (G.mono (A.mul_val _ _) G.top))

theorem identities {T : Set GroupIdentity} (p : Laws T A) :
    SatisfiesGroupIdentities (Points G h) T := by
  intro w hw x
  choose y hy using fun i => A.extend (x i).raw
  have e (i) : Same G (x i).raw (A.val (y i)) := G.mono (hy i) (x i).full
  have k := eval x y e w.2.1
  rw [p w hw y] at k
  exact ext (Same.trans k (Same.symm (eval x y e w.2.2)))

end Points
end IU1796.Groups
