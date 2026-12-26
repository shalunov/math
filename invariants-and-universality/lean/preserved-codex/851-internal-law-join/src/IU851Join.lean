import IU851NullLaws
open IU823FO IU16410 Classical
noncomputable section
namespace IU851.Join
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 1900000
set_option maxRecDepth 3500

def ProviderCoin (M : Model.{u}) (c : M.obj) :=
  IU845.Fair M.omega (C M) (full M) c

def Tests (M : Model.{u}) (F : M.obj → Prop) (Y W : M.obj) :=
  ∃ c, F c ∧ IU845.Commutes M.omega (C M) c M.empty Y W

def Covered (M : Model.{u}) (P : M.obj → Prop) (Y q W : M.obj) :=
  ∃ μ, P μ ∧ CoversSmall M Y q W μ

/-- Inclusion of Borel null ideals, independent of q, κ, W and Y. -/
def NoMoreNull (M : Model.{u}) (f g : M.obj) :=
  ∀ E, Borel M E → IU845.At f E M.empty → IU845.At g E M.empty

theorem recode_null (f : M.obj) :
    NoMoreNull M f (recode M f) ∧ NoMoreNull M (recode M f) f :=
  ⟨fun _ _ h => (recode_zero _ _).mpr ((edge845 _ _ _).mp h),
   fun _ _ h => (edge845 _ _ _).mpr ((recode_zero _ _).mp h)⟩

theorem tests_mono {F G : M.obj → Prop} (Y W : M.obj)
    (u : ∀ c, F c → ∃ b, G b ∧ NoMoreNull M c b) :
    Tests M F Y W → Tests M G Y W := by
  rintro ⟨c,f,t⟩
  obtain ⟨b,g,d⟩ := u c f
  refine ⟨b,g,fun H r => ?_⟩
  obtain ⟨B,l,s⟩ := t H r
  refine ⟨B,l,fun y a => ?_⟩
  obtain ⟨E,e,z,n⟩ := s y a
  exact ⟨E,e,d E ((borel E).mp e) z,n⟩

def BorelDomain (M : Model.{u}) (g : M.obj) :=
  ∀ E, Borel M E → (IU845.At g E M.empty ↔ read M g E = M.empty)

theorem domain851 {g : M.obj} (p : BorelProb M g) : BorelDomain M g :=
  fun _ b => zero_event g p b

theorem domain845 {g : M.obj} (p : ProviderProb M g) : BorelDomain M g := by
  intro E b
  refine ⟨fun h => (typed p.1.1 h).2.2,fun h => ?_⟩
  have a := at_read p.1.1 ((borel _).mpr b)
  rwa [h] at a

theorem covered_mono {F G : M.obj → Prop} (Y q W : M.obj)
    (d : ∀ a, F a → BorelDomain M a) (e : ∀ a, G a → BorelDomain M a)
    (u : ∀ c, F c → ∃ b, G b ∧ NoMoreNull M c b) :
    Covered M F Y q W → Covered M G Y q W := by
  rintro ⟨c,f,t⟩
  obtain ⟨b,g,m⟩ := u c f
  refine ⟨b,g,fun A a n => ?_⟩
  obtain ⟨E,k,z,r⟩ := t A a n
  exact ⟨E,k,(e b g E k).mp (m E k ((d c f E k).mpr z)),r⟩

theorem tests851 {Y W : M.obj} (h : Ultra M Y W) :
    LawCommutation M Y (kappa M Y W) ↔ Tests M (Fair M) Y W := by
  rw [←laws_commute_iff h]
  exact exists_congr fun c => and_congr_right fun f => (sections Y W c f.1).symm

/-- Everything needed to instantiate the public theorem on the same
model for each fair law in its domain, plus the exact two comparisons
in the original language. No zero-one theorem is invoked here. -/
theorem join851 (M : Model.{u}) (ad : AD M) (Y q κ : M.obj)
    (s : Surjection M Y q) (c : CountableFibres M Y q) (k : BinaryLaw M Y κ) :
    let W := fullSets M Y κ
    IU845.ZF M.obj ∧ IU845.Omega M.omega ∧ IU845.AD M.omega ∧
    IU845.Power M.omega (C M) ∧ IU845.One M.omega (full M) ∧
    IU845.QuotientMap M.omega (C M) Y q ∧ IU845.UF Y W ∧
    IU845.Complete M.omega Y W ∧ IU845.Indicator M.empty (full M) Y W (recode M κ) ∧
    (∀ τ, IU845.Indicator M.empty (full M) Y W τ → τ = recode M κ) ∧
    (∀ coin, ProviderCoin M coin →
      IU845.Scope M.omega (C M) coin M.empty (full M) Y q ∧
      IU845.Probability M.omega (full M) Y (recode M κ) (fun A => IU845.Sub A Y)) ∧
    (∀ H, IU845.Relation (C M) Y H ↔ Rel M Y H) ∧
    (∀ A, IU845.Borel M.omega (C M) A ↔ Borel M A) ∧
    (LawCommutation M Y κ ↔ Tests M (Fair M) Y W) ∧
    (LawRepresentation M Y q κ ↔ Covered M (BorelProb M) Y q W) ∧
    (IU845.Represented M.omega (C M) (full M) Y q (recode M κ) ↔
      Covered M (ProviderProb M) Y q W) := by
  let W := fullSets M Y κ
  have h : Ultra M Y W := binary_ultra k
  have e : kappa M Y W = κ := recover_law k
  refine ⟨host M,sameOmega M,ad845 ad,M.power_spec _,one845 M,quotient s c,
    ultrafilter h,complete845 ad h,?_,?_,?_,relations Y,borel,?_,?_,?_⟩
  · have r := lift_indicator Y W
    rw [e] at r
    exact r
  · exact fun τ i => (indicator_unique i).trans (congrArg _ e)
  · intro coin f
    exact ⟨scope845 ad s c f,e ▸ probability845 ad h (typed f.1.1.1 f.1.2).2.1⟩
  · have r := tests851 h
    rw [e] at r
    exact r
  · have r := represented851 s h
    rw [e] at r
    exact r
  · have r := represented845 ad s h
    rw [e] at r
    exact r

/-- Keep the original probability classes explicit. The second side
still needs the existence and law-transport argument. -/
theorem remaining851 (M : Model.{u}) :
    Representation851 M ↔
    (AD M → ∀ Y q κ, Surjection M Y q → CountableFibres M Y q → BinaryLaw M Y κ →
      (Tests M (Fair M) Y (fullSets M Y κ) ↔ Covered M (BorelProb M) Y q (fullSets M Y κ))) := by
  rw [representation_851_exact_reduction]
  unfold ZeroOneClause
  apply imp_congr_right
  intro ad
  apply forall_congr'
  intro Y
  apply forall_congr'
  intro q
  apply forall_congr'
  intro κ
  apply imp_congr_right
  intro s
  apply imp_congr_right
  intro c
  apply imp_congr_right
  intro k
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,t,r,_⟩ := join851 M ad Y q κ s c k
  exact iff_congr t r

end IU851.Join
