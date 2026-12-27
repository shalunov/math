import WordLimits1796

/-! The graphs on the completed vector spaces. Addition and the scalar
action are the slices at t = 1 and y = 0 of the affine graph. -/
noncomputable section
namespace IU1796.Selector
open Filter Topology EastonBV EastonBV.Name IU1631 IU1632 IU1794 IU1794.Extension
open FixedCardinal FixedCardinal.SectionHost UniformSpace ClarksonHost
universe u v
attribute [local instance] realSpace restricted codedSpace
variable {M : Hull.{u}} {G : Generic M C.{u}} {h : Closed M} {F : Subfield ℝ}
  {E : Type v} [NormedAddCommGroup E] [NormedSpace ℚ E] {a : Row.{u}}
  {π : carrier h →ₗ[ℚ] E} {P : IU1796.Presentation G Label.{u} E}

def first : Word.{u} := fun _ i _ _ => addr i
def affine : Word.{u} := fun r i j k => r • addr i + addr j - addr k

theorem word_affine (f : Form h G a π) (p : Presented h a π P)
    (r : ℚ) (i j k : Trace M Label.{u}) :
    Tracks G (a (affine r i.val j.val k.val))
      ‖(r : ℝ) • P.atLabel i + P.atLabel j - P.atLabel k‖ := by
  have t := f.2 (r • labels h i + labels h j - labels h k)
  rw [map_sub,map_add,map_smul,← p.1,← p.1,← p.1] at t
  have eq : (r : ℝ) • P.atLabel i = r • P.atLabel i := realOrbit_rat (P.atLabel i) r
  rw [eq,IU1796.Presentation.atLabel,IU1796.Presentation.atLabel,IU1796.Presentation.atLabel,
    ← Completion.coe_smul,← Completion.coe_add,← Completion.coe_sub,Completion.norm_coe]
  exact t

theorem word_first (f : Form h G a π) (p : Presented h a π P)
    (r : ℚ) (i j k : Trace M Label.{u}) :
    Tracks G (a (first r i.val j.val k.val)) ‖P.atLabel i‖ := by
  rw [IU1796.Presentation.norm_at,p.1]
  exact f.2 (labels h i)

def normTest (a : Row.{u}) : Four.{u} := fun e f g k => sameCut (readLimit a first e f g k) e
def actionTest (a : Row.{u}) : Four.{u} := fun e f g k =>
  sameCut (readLimit a affine e f g k) (constCut 0)

def AlgebraNames (m : Model G K fixedTheta) (sl : Slots M C.{u})
    (hf : ∀ x : ℝ, x ∈ F ↔ RealIn G x) (P : IU1796.Presentation G Label.{u} E)
    (T : Submodule F (Completion E)) : Prop :=
  ∃ N A : W.{u}, Own M N ∧ Own M A ∧
    ∀ (r : F) (x y z : T) (s t v w : W.{u}) (hs : Own M s), Own M t → Own M v → Own M w →
    value G s hs = repr m sl hf r →
    StreamPoint P x.val t → StreamPoint P y.val v → StreamPoint P z.val w →
    (In G (tuple s t v w) N ↔ ‖x‖ = r.val) ∧ (In G (tuple s t v w) A ↔ r • x + y = z)

theorem algebra_names :
    ∀ᶠ M in club, ∀ G : Generic M C.{u}, ∀ (m : Model G K fixedTheta) (sl : Slots M C.{u})
      (F : Subfield ℝ) (hf : ∀ x : ℝ, x ∈ F ↔ RealIn G x) (h : Closed M)
      (a : Row.{u}), Has M a → ∀ (E : Type v) [NormedAddCommGroup E] [NormedSpace ℚ E]
      (π : carrier h →ₗ[ℚ] E) (P : IU1796.Presentation G Label.{u} E)
      (T : Submodule F (Completion E)), Form h G a π → Presented h a π P → AlgebraNames m sl hf P T := by
  filter_upwards [read_limit first.{u},read_limit affine.{u},four_read.{u},arithmetic.{u},
    input_iff.{u,v},diagonalS fun a : Row.{u} => (has (normTest a)).and (has (actionTest a))]
    with M nr ar fr ops inp o G m sl F hf h a ha E _ _ π P T f p
  have n := fr G _ (o a ha).1
  have act := fr G _ (o a ha).2
  refine ⟨_,_,n.1,act.1,?_⟩
  intro r x y z s t v w hs ht hv hw rs xt yv zw
  obtain ⟨i,hi,li⟩ := (inp G E P _ _).mp xt
  obtain ⟨j,hj,lj⟩ := (inp G E P _ _).mp yv
  obtain ⟨k,hk,lk⟩ := (inp G E P _ _).mp zw
  constructor
  · apply n.2 m sl F hf r i j k s t v w hs ht hv hw rs hi hj hk
    intro e b c d he hb hc hd bi cj dk
    have l := nr G a ha e b c d _ i j k he hb hc hd bi cj dk
      (fun n _ => ‖P.atLabel (i n)‖) ‖x.val‖
      (fun n q => word_first f p q (i n) (j n) (k n)) (fun _ _ => li.norm)
    exact equal_iff (ops G) l he
  · apply act.2 m sl F hf r i j k s t v w hs ht hv hw rs hi hj hk
    intro e b c d he hb hc hd bi cj dk
    have l := ar G a ha e b c d _ i j k he hb hc hd bi cj dk
      (fun n q => ‖(q : ℝ) • P.atLabel (i n) + P.atLabel (j n) - P.atLabel (k n)‖)
      ‖r.val • x.val + y.val - z.val‖
      (fun n q => word_affine f p q (i n) (j n) (k n))
      (fun _ close' => ((((close_tends close').smul li).add lj).sub lk).norm)
    have zero := (ops G).rat 0
    rw [norm_zero] at zero
    exact (equal_iff (ops G) l zero).trans
      (norm_eq_zero.trans (sub_eq_zero.trans (Subtype.val_inj (a := r • x + y) (b := z))))

end IU1796.Selector
