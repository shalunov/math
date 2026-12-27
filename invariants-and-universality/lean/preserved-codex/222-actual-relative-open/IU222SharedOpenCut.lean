import IU222SharedCompactCounts

/-! The canonical fair open-set cut on the existing marked-cylinder
code, with every query decided by internally finite cylinder unions.
No completed probability measure or Borel integral is assumed. -/
open IU16410 IU823FO IU821FO Classical
open IU222FO.DigitPredictor IU222FO.SharedNatGraph

noncomputable section
namespace IU222FO.SharedOpenCut
universe u
variable {M I O : Model.{u}}
set_option maxHeartbeats 13000000
set_option maxRecDepth 6800

theorem hit_level_stage (W : Real M) (j n w : N M) :
    IU821FO.Hit W j n w ↔ Level n w ∧ WordStage W j n w := by
  constructor
  · rintro ⟨x,e,h⟩
    have le : n ≤ lo w := by rw [e,Cyl,lo_tab]; exact refl _
    have hCyl : InCyl x w := e.symm ▸ own x n
    exact ⟨⟨x,e⟩,(stage_iff_wordStage le hCyl).mp h⟩
  · rintro ⟨⟨x,e⟩,h⟩
    have le : n ≤ lo w := by rw [e,Cyl,lo_tab]; exact refl _
    have hCyl : InCyl x w := e.symm ▸ own x n
    exact ⟨x,e,(stage_iff_wordStage le hCyl).mpr h⟩

/-- Count every length-n cell in the actual bounded open union once;
refining the same finite union to a later level doubles for every extra
digit, and adding newly enumerated cylinders can only increase it. -/
theorem scaled_charge_mono (W : Real M) (j n d : N M) :
    stretch (charge W j n) d ≤ charge W j (plus n d) := by
  change stretch (size (stage W j n) n) d ≤ size (stage W j (plus n d)) (plus n d)
  rw [← size_scale (stageR W j n) (stageL W j n)]
  exact size_mono (stageR _ _ _) (stageR _ _ _) _ (stage_mono (leP _ _))

/-- A dyadic b/2^k lies strictly below the limit open cost exactly when
an actual finite level witnesses the strict comparison. -/
def Below (W : Real M) (j k b : N M) : Prop :=
  ∃ n, stretch b n < stretch (charge W j n) k

/-- A dyadic is an upper bound for the increasing open exhaustion. -/
def Upper (W : Real M) (j k b : N M) : Prop :=
  ∀ n, stretch (charge W j n) k ≤ stretch b n

theorem not_below_iff_upper (W : Real M) (j k b : N M) :
    ¬ Below W j k b ↔ Upper W j k b := by
  constructor
  · intro h n
    exact (total _ _).resolve_right fun t => h ⟨n,t⟩
  · rintro h ⟨n,hn⟩
    exact nlt (h n) hn

theorem fair_open_budget (W : Real M) (j : N M) : Upper W j j 1 ↔ Bound W j :=
  (bound_iff W j).symm

variable {Γ : Type u} {A : Ctx M Γ}
theorem belowD {W : Γ → Real M} {j k b : Γ → N M}
    (hW : RV A W) (hj : Num A j) (hk : Num A k) (hb : Num A b) :
    D A (fun a => Below (W a) (j a) (k a) (b a)) := by
  unfold Below
  apply D.exN
  let n := Num.norm (V.last A)
  exact (stretchD hb.up n).lt (stretchD (chargeD hW.up hj.up n) hk.up)

/-- A genuine internal code for the open lower dyadic cut. -/
theorem coded_below (W : Real M) (j : N M) :
    ∃ Q : Real M, ∀ k b, Mark Q k b ↔ Below W j k b := by
  let q := Num.norm (V.root M)
  exact mark_set (Below W j) (belowD (RV.const W) (Num.const j) q.lo q.hi)

variable (e : Embed I O)

theorem hit_iff (W : Real I) (j n w : N I) :
    IU821FO.Hit (e.real W) (e.nat j) (e.nat n) (e.nat w) ↔ IU821FO.Hit W j n w := by
  rw [hit_level_stage,hit_level_stage,e.level_iff]
  exact and_congr Iff.rfl ((e.wordNumberLink W).stage_iff j n w)

/-- The literal open evaluator agrees on every represented old real.
This does not identify the two universes of reals. -/
theorem old_open_eval (W r : Real I) (j : N I) :
    OpenAt (e.real W) (e.nat j) (e.real r) ↔ OpenAt W j r := by
  rw [covered,covered]
  apply (e.wordNumberLink W).exists_iff
  intro n
  have d : n ≤ lo (Cyl r n) := by rw [Cyl,lo_tab]; exact refl _
  have D : e.nat n ≤ lo (e.nat (Cyl r n)) := by rw [e.nat_cyl,Cyl,lo_tab]; exact refl _
  have c : InCyl (e.real r) (e.nat (Cyl r n)) := by rw [e.nat_cyl]; exact own _ _
  exact (stage_iff_wordStage D c).trans
    (((e.wordNumberLink W).stage_iff j n (Cyl r n)).trans
      (stage_iff_wordStage d (own r n)).symm)

theorem open_charge_eq (W : Real I) (j n : N I) :
    charge (e.real W) (e.nat j) (e.nat n) = e.nat (charge W j n) :=
  e.count_forward (hit_count W j n) (hit_iff e W j n)

theorem below_iff (W : Real I) (j k b : N I) :
    Below (e.real W) (e.nat j) (e.nat k) (e.nat b) ↔ Below W j k b := by
  apply (e.wordNumberLink W).exists_iff
  intro n
  change stretch (e.nat b) (e.nat n) <
    stretch (charge (e.real W) (e.nat j) (e.nat n)) (e.nat k) ↔ _
  rw [open_charge_eq e,← e.nat_stretch,← e.nat_stretch,e.nat_lt_iff]

theorem upper_iff (W : Real I) (j k b : N I) :
    Upper (e.real W) (e.nat j) (e.nat k) (e.nat b) ↔ Upper W j k b := by
  rw [← not_below_iff_upper,← not_below_iff_upper,below_iff e]

theorem bound_iff_between (W : Real I) (j : N I) :
    Bound (e.real W) (e.nat j) ↔ Bound W j := by
  rw [← fair_open_budget,← fair_open_budget,← e.nat_one,upper_iff e]

theorem small_iff_between (W : Real I) : Small (e.real W) ↔ Small W :=
  (e.wordNumberLink W).all_iff (bound_iff_between e W)

/-- The same single internally coded cut, viewed by the actual
membership embedding, answers every dyadic comparison in either model. -/
theorem shared_open_code (W : Real I) (j : N I) :
    ∃ Q : Real I, (∀ k b, Mark Q k b ↔ Below W j k b) ∧
      ∀ k b, Mark (e.real Q) k b ↔ Below (e.real W) (e.nat j) k b := by
  obtain ⟨Q,hQ⟩ := coded_below W j
  refine ⟨Q,hQ,fun k b => ?_⟩
  obtain ⟨k,rfl⟩ := e.nat_onto k
  obtain ⟨b,rfl⟩ := e.nat_onto b
  rw [e.mark_iff,below_iff e]
  exact hQ k b

end IU222FO.SharedOpenCut
