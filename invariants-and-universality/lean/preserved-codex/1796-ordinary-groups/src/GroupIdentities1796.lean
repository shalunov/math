import GroupClosure1796

noncomputable section
namespace IU1796.OrdinaryGroups
open Filter Topology EastonBV EastonBV.Name IU1631 IU1632 IU1794.Extension
open FixedCardinal FixedCardinal.SectionHost IU1796.Groups
universe u
variable {M : Hull.{u}} {G : Generic M C.{u}} {H : FilterOn M Cube.Condition.{u}}
open IU1794.Extension.Internal IU1794.Extension.Internal.Ordinary
variable {m : Interpretation G K fixedTheta} {D A : WTests.{u}} {d : Local M D} {a : Local M A}

open InvariantsUniversality.LeftCompletion InvariantsUniversality.ModelHistory

/-- Term evaluation by finite recursion using only the ordinary set graphs. -/
def computes {n : ℕ} (E R I : SetObj.{u}) (v : Fin n → SetObj.{u}) :
    GroupWord (Fin n) → SetObj.{u} → Prop
  | .letter i, z => z.Equiv (v i)
  | .one, z => z.Equiv E
  | .inv w, z => ∃ x, computes E R I v w x ∧ InvAt I x z
  | .mul w t, z => ∃ x y, computes E R I v w x ∧ computes E R I v t y ∧ MulAt R x y z

def Identities (X E R I : SetObj.{u}) (T : Set GroupIdentity) :=
  ∀ w ∈ T, ∀ v : Fin w.1 → SetObj.{u}, (∀ i, v i ∈ X) →
    ∃ z ∈ X, ∀ y, (computes E R I v w.2.1 y ↔ PSet.Equiv y z) ∧
      (computes E R I v w.2.2 y ↔ PSet.Equiv y z)

theorem computes_iff (l : Linked H m) (q : Names M D) {n : ℕ} {v : Fin n → SetObj.{u}}
    {f : Fin n → Points G d} (e : ∀ i, (v i).Equiv (pt H (f i))) (w : GroupWord (Fin n))
    (z : SetObj.{u}) :
    computes (read H D.unit) (read H (multGraph D)) (read H (inverseName D)) v w z ↔
      z.Equiv (pt H (w.eval f)) := by
  induction w generalizing z with
  | letter i =>
    exact ⟨fun h => PSet.Equiv.trans h (e i),fun h => PSet.Equiv.trans h (e i).symm⟩
  | one =>
    exact ⟨fun h => PSet.Equiv.trans h (read_unit l d).symm,
      fun h => PSet.Equiv.trans h (read_unit l d)⟩
  | inv w h =>
    rw [computes,GroupWord.eval]
    exact ⟨fun ⟨x,a,b⟩ => (inv_at l ((h x).mp a) z).mp b,
      fun t => ⟨_,(h _).mpr (.refl _),(inv_at l (.refl (pt H (w.eval f))) z).mpr t⟩⟩
  | mul w t h k =>
    rw [computes,GroupWord.eval]
    exact ⟨fun ⟨x,y,a,b,c⟩ => (mul_at l q ((h x).mp a) ((k y).mp b) z).mp c,
      fun r => ⟨_,_,(h _).mpr (.refl _),(k _).mpr (.refl _),
        (mul_at l q (.refl (pt H (w.eval f))) (.refl (pt H (t.eval f))) z).mpr r⟩⟩

theorem identities (l : Linked H m) (q : Names M D) {T : Set GroupIdentity}
    (h : SatisfiesGroupIdentities (Points G d) T) :
    Identities (car H D) (read H D.unit) (read H (multGraph D)) (read H (inverseName D)) T := by
  intro w hw v hv
  choose f e using fun i => (reps l d _).mp (hv i)
  refine ⟨_,(reps l d).mem (w.2.1.eval f),fun y => ⟨computes_iff l q e _ y,?_⟩⟩
  rw [h w hw f]
  exact computes_iff l q e _ y

theorem abelian (l : Linked H m) (q : Names M D) (h : ∀ x y : Points G d, x*y = y*x) :
    ∀ x ∈ car H D, ∀ y ∈ car H D, ∀ z,
      MulAt (read H (multGraph D)) x y z ↔ MulAt (read H (multGraph D)) y x z := by
  intro x hx y hy z
  obtain ⟨i,e⟩ := (reps l d _).mp hx
  obtain ⟨j,f⟩ := (reps l d _).mp hy
  rw [mul_at l q e f,mul_at l q f e,h i j]

end IU1796.OrdinaryGroups
