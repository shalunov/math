import IU222CompactPrefixLaw

/-! An exact arithmetic test for whether a coded closed set hits a given
input cylinder. It tests the given marks on internally finite words. -/
open IU16410 IU823FO IU821FO IU221FO Classical
noncomputable section
namespace IU222FO.DigitPredictor
universe u
variable {M : Model.{u}}
set_option autoImplicit false
set_option maxHeartbeats 10000000
set_option maxRecDepth 7000

def BitPrefix (w v : N M) :=
  ∀ i, i < lo w → bool (look w i) = bool (look v i)

def WordStage (W : Real M) (j n v : N M) :=
  ∃ t, lo t ≤ n ∧ Mark W j t ∧ BitPrefix t v

def SurvivingWord (W : Real M) (j w n : N M) :=
  ∃ v, lo v = plus (lo w) n ∧ BitPrefix w v ∧ ¬WordStage W j n v

def ClosedHit (W : Real M) (j w : N M) :=
  ∃ x : Real M, InCyl x w ∧ ¬OpenAt W j x

theorem inCyl_iff_bitPrefix {x : Real M} {w v : N M} (c : InCyl x v) (h : lo w ≤ lo v) :
    InCyl x w ↔ BitPrefix w v :=
  ⟨fun b i hi => (b i hi).symm.trans (c i (tll hi h)),
    fun b i hi => (c i (tll hi h)).trans (b i hi).symm⟩

theorem stage_iff_wordStage {W : Real M} {j n v : N M} {x : Real M}
    (h : n ≤ lo v) (c : InCyl x v) : stage W j n x ↔ WordStage W j n v := by
  constructor
  · rintro ⟨t,a,b,z⟩
    exact ⟨t,a,b,(inCyl_iff_bitPrefix c (ll a h)).mp z⟩
  · rintro ⟨t,a,b,z⟩
    exact ⟨t,a,b,(inCyl_iff_bitPrefix c (ll a h)).mpr z⟩

theorem survivingWord_iff (W : Real M) (j w n : N M) :
    SurvivingWord W j w n ↔ ∃ x : Real M, InCyl x w ∧ ¬stage W j n x := by
  constructor
  · rintro ⟨v,l,g,h⟩
    have r := unword_cyl v
    exact ⟨unword v,(inCyl_iff_bitPrefix r (l.symm ▸ leP (lo w) n)).mpr g,
      fun a => h ((stage_iff_wordStage (l.symm ▸ leQ (lo w) n) r).mp a)⟩
  · rintro ⟨x,g,h⟩
    let k := plus (lo w) n
    let v := Cyl x k
    have l : lo v = k := by unfold v Cyl; exact lo_tab _ _
    have r : InCyl x v := own _ _
    exact ⟨v,l,(inCyl_iff_bitPrefix r (l.symm ▸ leP (lo w) n)).mp g,
      fun a => h ((stage_iff_wordStage (l.symm ▸ leQ (lo w) n) r).mpr a)⟩

/-- The right-hand side quantifies only over the model's numerical words
    and a fixed binary mark code, including at nonstandard internal levels. -/
theorem closedHit_iff_survivingWords (W : Real M) (j w : N M) :
    ClosedHit W j w ↔ ∀ n, SurvivingWord W j w n := by
  constructor
  · rintro ⟨x,h,no⟩ n
    exact (survivingWord_iff _ _ _ _).mpr ⟨x,h,fun g => no (stage_open _ g)⟩
  · intro h
    let F := fun n x => (lo w ≤ n → InCyl x w) ∧ ¬stage W j n x
    have d : ChoiceDef M F := fun n x => (((Num.const (lo w)).le n).imp
      (inCylD x (Num.const w))).and (stageD (RV.const W) (Num.const j) n x).neg
    have a : AntitoneR F := fun _ _ le x t =>
      ⟨fun b => t.1 (ll b le),fun b => t.2 (stage_mono le x b)⟩
    have l (n) : Local n (F n) := fun x y e t =>
      ⟨fun le => (t.1 le).transfer (e.mono le),(stageL _ _ _).neg x y e t.2⟩
    have alive (n) : ∃ x, F n x := by
      obtain ⟨x,c,b⟩ := (survivingWord_iff _ _ _ _).mp (h n)
      exact ⟨x,fun _ => c,b⟩
    obtain ⟨x,e⟩ := nested d a l alive
    refine ⟨x,(e (lo w)).1 (refl _),?_⟩
    intro u
    obtain ⟨n,q⟩ := (covered _ _ _).mp u
    exact (e n).2 q

end IU222FO.DigitPredictor
