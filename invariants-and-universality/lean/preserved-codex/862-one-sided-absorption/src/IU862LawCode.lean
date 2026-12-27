import IU862CylinderClosure

open IU16410 IU823FO IU882 Classical
noncomputable section
namespace IU862.Native.Bridge
open IU862.Native.Arithmetic IU862.Native.Iteration IU862.Native.Iteration.Raw
universe u
variable {M : Model.{u}} {μ ν : M.obj}
set_option maxHeartbeats 3200000
set_option maxRecDepth 5200

theorem probability_eq_diff (m : BorelProbability M μ) (v : BorelProbability M ν)
    {A B : M.obj} (a : M.mem A (ActualBorel M)) (b : M.mem B (ActualBorel M))
    (sub : M.sub B A)
    (eqA : IU823FO.read M μ A = IU823FO.read M ν A)
    (eqB : IU823FO.read M μ B = IU823FO.read M ν B) :
    IU823FO.read M μ (ClopenDiff M A B) = IU823FO.read M ν (ClopenDiff M A B) := by
  have d := borel_diff_two a b
  have disj : ∀ x, ¬ (M.mem x (ClopenDiff M A B) ∧ M.mem x B) :=
    fun _ h => ((clopenDiff_spec _ _ _).mp h.1).2 h.2
  have un : TapeUnion M (ClopenDiff M A B) B = A := by
    apply M.ext
    intro x
    rw [tapeUnion_spec, clopenDiff_spec]
    exact ⟨fun h => h.elim And.left (sub x),
      fun h => (Classical.em (M.mem x B)).elim Or.inr (fun t => Or.inl ⟨h,t⟩)⟩
  have eq : CutAdd M (IU823FO.read M μ (ClopenDiff M A B)) (IU823FO.read M μ B) =
      CutAdd M (IU823FO.read M ν (ClopenDiff M A B)) (IU823FO.read M μ B) := by
    rw [← probability_add_two m d b disj,un,eqA,eqB,← probability_add_two v d b disj,un]
  have e := bounded_cut_cancel _ _ _ (m.1.2 _ d) (v.1.2 _ d) (m.1.2 _ b)
    (probability_cut_bounded m d) (probability_cut_bounded v d) (probability_cut_bounded m b)
    (fun _ h => eq ▸ h)
  have f := bounded_cut_cancel _ _ _ (v.1.2 _ d) (m.1.2 _ d) (m.1.2 _ b)
    (probability_cut_bounded v d) (probability_cut_bounded m d) (probability_cut_bounded m b)
    (fun _ h => eq.symm ▸ h)
  exact M.ext _ _ (fun x => ⟨e x,f x⟩)

theorem tapeCylinder_zero (r : Real M) : TapeCylinder M 0 r = C M := by
  apply M.ext
  intro p
  rw [tapeCylinder_spec]
  exact ⟨And.left,fun h => ⟨h,fun i hi => (lt0 i hi).elim⟩⟩

theorem meet_empty_left (X : M.obj) : TapeMeet M M.empty X = M.empty :=
  M.ext _ _ fun p => (tapeMeet_spec _ _ _).trans
    ⟨And.left,fun h => (M.empty_spec p h).elim⟩

def CylinderAgreement (M : Model.{u}) (μ ν X : M.obj) : Prop :=
  ∀ n : N M, ∀ r : Real M,
    IU823FO.read M μ (TapeMeet M (TapeCylinder M n r) X) =
    IU823FO.read M ν (TapeMeet M (TapeCylinder M n r) X)

theorem dCylinderAgreement (μ ν : M.obj) : D (base M) (CylinderAgreement M μ ν) := by
  unfold CylinderAgreement
  apply D.allN
  apply D.allR
  let t := rvTapeCylinder (Num.norm (V.last (base M))).up (RV.view (V.last (base M).up))
  exact ((V.const μ).rd (vTapeMeet t (V.root M).up.up)).eq
    ((V.const ν).rd (vTapeMeet t (V.root M).up.up))

/-- Within the model the probability graph is fixed by its masses on all
internal cylinders, including cylinders of nonstandard length. -/
theorem probability_eq_of_cylinders (m : BorelProbability M μ) (v : BorelProbability M ν)
    (agree : ∀ n : N M, ∀ r : Real M,
      IU823FO.read M μ (TapeCylinder M n r) = IU823FO.read M ν (TapeCylinder M n r)) :
    μ = ν := by
  obtain ⟨P,p⟩ := sep (ActualBorel M) (dCylinderAgreement μ ν)
  have sub : M.sub P (ActualBorel M) := fun _ h => ((p _).mp h).1
  have top : M.mem (C M) P := by
    refine (p _).mpr ⟨(actualBorel_sigma M).2.1,fun n r => ?_⟩
    rw [meet_top (native_borel_cylinder n r)]
    exact agree n r
  have diff (X Y : M.obj) (x : M.mem X P) (y : M.mem Y P) (s : M.sub Y X) :
      M.mem (ClopenDiff M X Y) P := by
    obtain ⟨a,h⟩ := (p _).mp x
    obtain ⟨b,k⟩ := (p _).mp y
    refine (p _).mpr ⟨borel_diff_two a b,fun n r => ?_⟩
    rw [meet_diff]
    have c := native_borel_cylinder n r
    apply probability_eq_diff m v (borel_meet c a) (borel_meet c b) _ (h n r) (k n r)
    intro z hz
    rw [tapeMeet_spec] at hz ⊢
    exact ⟨hz.1,s _ hz.2⟩
  have un (G : M.obj) (g : Maps M M.omega P G) (d : DisjointRoster M G) :
      M.mem (RosterUnion M G) P := by
    have g' : Maps M M.omega (ActualBorel M) G := ⟨g.1,fun i hi => sub _ (g.2 i hi)⟩
    refine (p _).mpr ⟨(actualBorel_sigma M).2.2.2 G g',fun n r => ?_⟩
    obtain ⟨F,f,h,e,u⟩ := meet_disjoint_union d (TapeCylinder M n r)
    have wf : Maps M M.omega (ActualBorel M) F := by
      refine ⟨f,fun i hi => ?_⟩
      let j : N M := ⟨i,hi⟩
      change M.mem (IU823FO.read M F j.v) _
      rw [e]
      exact borel_meet (native_borel_cylinder n r) (g'.2 i hi)
    have eq : Values M μ F = Values M ν F := by
      apply maps_eq_at (probability_values_maps m wf) (probability_values_maps v wf)
      intro i hi
      let j : N M := ⟨i,hi⟩
      change IU823FO.read M (Values M μ F) j.v = IU823FO.read M (Values M ν F) j.v
      rw [values_read,values_read,e]
      exact ((p _).mp (g.2 i hi)).2 n r
    rw [← u,m.2.2.2 F wf h,v.2.2.2 F wf h,eq]
  have cy (n : N M) (r : Real M) : Preserves M P (TapeCylinder M n r) := by
    intro X x
    obtain ⟨a,h⟩ := (p _).mp x
    refine (p _).mpr ⟨borel_meet a (native_borel_cylinder n r),fun k s => ?_⟩
    rw [meet_sym X,← meet_assoc]
    rcases total k n with l|l
    · rcases meet_cylinder_sub l s r with q|q
      · rw [q,meet_empty_left,m.2.1,v.2.1]
      · rw [q]
        exact h n r
    · rw [meet_sym (TapeCylinder M k s)]
      rcases meet_cylinder_sub (.inr l) r s with q|q
      · rw [q,meet_empty_left,m.2.1,v.2.1]
      · rw [q]
        exact h k s
  apply graphOn_eq m.1.1 v.1.1
  intro X x
  have e := sigma_preserves sub diff un cy X x _ top
  rw [meet_sym,meet_top x] at e
  have q := ((p _).mp e).2 0 (blank M)
  rwa [tapeCylinder_zero,meet_sym,meet_top x] at q

/-- The three fields are length, word and test point in a rational cut.
All three are coded by the model's own pairing operation. -/
def LawBit (M : Model.{u}) (μ : M.obj) (i : N M) : Prop :=
  M.mem (hi (hi i)).v
    (IU823FO.read M μ (TapeCylinder M (lo i) (WordTape (lo (hi i)))))

theorem dLawBit {Γ : Type u} {A : Ctx M Γ} {f : Γ → M.obj} {i : Γ → N M}
    (d : V A f) (j : Num A i) : D A (fun a => LawBit M (f a) (i a)) :=
  j.hi.hi.v.mem (d.rd (rvTapeCylinder j.lo (rvWordTape j.hi.lo)))

def lawCode (M : Model.{u}) (μ : M.obj) : M.obj :=
  collect M fun x => M.mem x M.omega ∧ LawBit M μ (asN M x)

theorem lawCode_spec (μ x : M.obj) :
    M.mem x (lawCode M μ) ↔ M.mem x M.omega ∧ LawBit M μ (asN M x) :=
  collect_spec _ (sep M.omega (dLawBit (V.const μ) (Num.norm (V.root M)))) x

theorem lawCode_sub (μ : M.obj) : M.sub (lawCode M μ) M.omega :=
  fun x h => ((lawCode_spec μ x).mp h).1

theorem lawCode_real (μ : M.obj) : M.mem (lawCode M μ) (C M) :=
  (M.power_spec _ _).mpr (lawCode_sub μ)

theorem vLawCode {Γ : Type u} {A : Ctx M Γ} {f : Γ → M.obj}
    (d : V A f) : V A (fun a => lawCode M (f a)) := by
  apply V.spec (r := fun a z => ∀ x, M.mem x z ↔ M.mem x M.omega ∧ LawBit M (f a) (asN M x))
  · apply D.all
    exact ((V.last _).mem (V.last A).up).iff
      (((V.last _).mem (V.const M.omega)).and (dLawBit d.up.up (Num.norm (V.last _))))
  · intro a z
    exact ⟨fun h => M.ext _ _ fun x => (h x).trans (lawCode_spec (f a) x).symm,
      fun e => e.symm ▸ lawCode_spec (f a)⟩

def lawReal (M : Model.{u}) (μ : M.obj) : Real M := ⟨lawCode M μ,lawCode_sub μ⟩

theorem rvLawReal {Γ : Type u} {A : Ctx M Γ} {f : Γ → M.obj} (d : V A f) :
    RV A (fun a => lawReal M (f a)) := vLawCode d

theorem lawCode_bit (μ : M.obj) (n w k : N M) :
    M.mem (cp n (cp w k)).v (lawCode M μ) ↔
      M.mem k.v (IU823FO.read M μ (TapeCylinder M n (WordTape w))) := by
  rw [lawCode_spec,and_iff_right (N.ok _),asN_v,LawBit,lo_cp,hi_cp,lo_cp,hi_cp]

theorem cylinder_word_eq (n : N M) (r : Real M) :
    TapeCylinder M n r = TapeCylinder M n (WordTape (IU821FO.Cyl r n)) := by
  have h : TapePrefix M n r (WordTape (IU821FO.Cyl r n)) :=
    IU821FO.agreeCyl (wordTape_in _)
  apply M.ext
  intro p
  rw [tapeCylinder_spec,tapeCylinder_spec]
  exact and_congr_right fun _ =>
    ⟨fun a i hi => (h i hi).symm.trans (a i hi),fun a i hi => (h i hi).trans (a i hi)⟩

/-- Equality of the codes of two actual Borel probability graphs implies
equality of their entire graphs, without a choice of representatives. -/
theorem lawCode_inj (m : BorelProbability M μ) (v : BorelProbability M ν)
    (h : lawCode M μ = lawCode M ν) : μ = ν := by
  apply probability_eq_of_cylinders m v
  intro n r
  rw [cylinder_word_eq n r]
  let w := IU821FO.Cyl r n
  have c := native_borel_cylinder n (WordTape w)
  apply numerical_cut_ext (m.1.2 _ c) (v.1.2 _ c)
  intro q
  exact (lawCode_bit μ n w (cp q.num q.den)).symm.trans
    ((iff_of_eq (congrArg (M.mem (cp n (cp w (cp q.num q.den))).v) h)).trans
      (lawCode_bit ν n w (cp q.num q.den)))

end IU862.Native.Bridge
end
