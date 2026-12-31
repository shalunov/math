import MartinLR.Recovery.Envelope
import FirstJump.Internal.Shifted.Condition
open IU16410 IU823FO IU821FO IU8111 IU8114
open FirstJump.Minima.Internal FirstJump.Internal.Shifted
open Classical RR.Internal Computes
noncomputable section
namespace MartinLR.Recovery
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 3000000
set_option maxRecDepth 4600
variable {Γ : Type u} {A : Ctx M Γ}
variable {x y z r s t b m c U W : Real M} {i j k n w : N M}
variable {P Q : Real M → Prop} {a d f : Fn M}

open RR.Internal.Chart RR.Internal.Consumer
variable {B : Real M} {H : Real M → Prop} {R : Real M → Real M → Prop}
variable {F : Real M → M.obj} {obs : Real M → Real M}

/-- Selection on a positive set. The program pair works on one cylinder
simultaneously for all levels. -/
theorem positive_program (ad : AD M) {G : N M → Real M → Prop}
    (d : ChoiceDef M G) (a : Positive P) (u : AE (fun s => P s → ∃ i, G i s)) :
    ∃ i w, NearFull (G i) w := by
  obtain ⟨k,v⟩ := a
  have p : ∃ i, ¬Thin (G i) (plus (S k) (S i)) := by
    apply Classical.byContradiction
    intro n
    have e := thin_sum (k:=S k) ad d (fun i => not_not.mp fun h => n ⟨i,h⟩)
    apply v
    apply ((u (S k)).either e).sub
    intro s q
    exact or_iff_not_imp_left.mpr fun f => (not_not.mp f) q
  obtain ⟨i,j⟩ := p
  exact ⟨i,dense_cylinder ad (fun x => d (Num.const _) x) ⟨_,j⟩⟩

def ProjectedRow (b B m z r : Real M) (i : N M) (s : Real M) :=
  Regular B s ∧ TwoTests (join r s) (join (present b B s) m) z i

theorem projected_choice (b B m z r : Real M) : ChoiceDef M (ProjectedRow b B m z r) :=
  fun i s => (regularD B s).and
    (testsD ((RV.const r).join s) ((presentD b B s).join (RV.const m)) (RV.const _) i)

/-- Hypothesis (1) at a single array, before transport along the adjoining
identity. The upper oracle is any real reducible to the whole marked array
joined to its base. Only z is observed. -/
def Witness (F : Real M → M.obj) (y m z : Real M) :=
  ∃ f w i, F y = degree f ∧ TLe w (join y m) ∧ TwoTests f w z i

theorem projected_condition (ad : AD M) (p : Coordinates B)
    (u : EffectivelyClosed b H) (l : Least R (Envelope b B H) m)
    (rv : ∀ v, TLe b v → Least R (Fiber H v) m → MartinLof v m ∧ Witness F v m z)
    (g : AE (fun t => AE (fun s => ShiftEq F b B t s))) :
    AE (fun t => Regular B t ∧ MarkAt R (present b B t) m ∧
      ∀ r, F (present b B t) = degree r →
        ∃ i w, NearFull (ProjectedRow b B m z r i) w) := by
  obtain ⟨a,c,q,h⟩ := common_mark p u l (fun v d e => (rv v d e).1)
  apply (a.both g).mono
  rintro t ⟨⟨v,e⟩,k⟩
  refine ⟨v,e,?_⟩
  intro r y
  apply positive_program ad (projected_choice b B m z r) h
  apply k.mono
  intro s j b₁
  obtain ⟨b₂,t₁⟩ := restrict_least l q p b₁
  obtain ⟨f,w,i,df,dw,di⟩ := (rv _ (join_l _ _) t₁).2
  have d := (degree_eq _ _).mp (j r f y df)
  obtain ⟨o,do₁⟩ := di.transport ((join_l _ _).trans d.2) dw
  exact ⟨o,b₂,do₁⟩

/-- The graph selected before the probability constraints is shared across
all shifts. No single program or representative of F is selected globally. -/
theorem shifted_projection (ad : AD M) (dc : DC M) (f : DegreeMap F)
    (growth : OnCone (Raises F)) (code : EffectivelyClosed x H)
    (rv : ∀ v m, TLe x v → Least R (Fiber H v) m →
      MartinLof v m ∧ Witness F v m (obs m)) :
    OnCone (fun b => ∀ B, Coordinates B → ∀ m, Least R (Envelope b B H) m →
      AE (fun t => Regular B t ∧ MarkAt R (present b B t) m ∧
        ∀ r, F (present b B t) = degree r →
          ∃ i w, NearFull (ProjectedRow b B m (obs m) r i) w)) := by
  obtain ⟨a,g⟩ := joined_shift ad dc f growth
  refine ⟨join a x,fun b y B p m e => ?_⟩
  have h := (join_r _ _).trans y
  exact projected_condition ad p (ec_mono code h) e
    (fun v u l => rv v m (h.trans u) l) (g b ((join_l _ _).trans y) B p)

end MartinLR.Recovery
