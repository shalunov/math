import IU13BObstruction

/-! §13.B.1, line 3414. The exact public Wadge payoffs as projections
of coanalytic predicates, in both polarities, including illegal plays.
No determinacy theorem is used here. -/
noncomputable section
namespace IU13B.Projective
open Set InvariantsUniversality.BT13B InvariantsUniversality.BorelWadge
open scoped Classical Stream'.Discrete

variable {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]

def Sigma2 (D : Set X) : Prop :=
  ∃ R : Set (X × Tape × Tape), MeasurableSet R ∧
    ∀ x, x ∈ D ↔ ∃ a : Tape, ∀ b : Tape, (x,a,b) ∈ R

def Delta2 (D : Set X) : Prop := Sigma2 D ∧ Sigma2 Dᶜ

def split (k : ℕ → ℕ ⊕ ℕ) (t : Tape) : Tape :=
  fun n => t (Equiv.natSumNatEquivNat (k n))

def join (u v : Tape) : Tape :=
  fun n => Sum.elim u v (Equiv.natSumNatEquivNat.symm n)

theorem split_measurable (k : ℕ → ℕ ⊕ ℕ) : Measurable (split k) :=
  Measurable.of_eval fun _ => measurable_pi_apply _

theorem fst_join (u v : Tape) : split Sum.inl (join u v) = u := by
  funext n
  simp [split,join]

theorem snd_join (u v : Tape) : split Sum.inr (join u v) = v := by
  funext n
  simp [split,join]

def take (k : ℕ → ℕ ⊕ ℕ) (p : X × Tape × Tape) :=
  (p.1,split k p.2.1,split k p.2.2)

theorem take_measurable (k : ℕ → ℕ ⊕ ℕ) : Measurable (take (X := X) k) :=
  measurable_fst.prodMk (((split_measurable k).comp measurable_snd.fst).prodMk
    ((split_measurable k).comp measurable_snd.snd))

variable {D E : Set X}

theorem Sigma2.preimage (hd : Sigma2 D) {f : Y → X} (hf : Measurable f) :
    Sigma2 (f ⁻¹' D) := by
  obtain ⟨R,m,h⟩ := hd
  exact ⟨(fun p : Y × Tape × Tape => (f p.1,p.2)) ⁻¹' R,
    m.preimage ((hf.comp measurable_fst).prodMk measurable_snd),fun y => h (f y)⟩

theorem Sigma2.inter (hd : Sigma2 D) (he : Sigma2 E) : Sigma2 (D ∩ E) := by
  obtain ⟨R,m,h⟩ := hd
  obtain ⟨S,n,k⟩ := he
  refine ⟨take Sum.inl ⁻¹' R ∩ take Sum.inr ⁻¹' S,
    (m.preimage (take_measurable _)).inter (n.preimage (take_measurable _)),fun x => ?_⟩
  simp only [mem_inter_iff,h,k,mem_preimage,take]
  constructor
  · rintro ⟨⟨a,u⟩,b,v⟩
    exact ⟨join a b,fun c => by rw [fst_join,snd_join]; exact ⟨u _,v _⟩⟩
  · rintro ⟨a,u⟩
    constructor
    · refine ⟨split Sum.inl a,fun b => ?_⟩
      simpa only [fst_join] using (u (join b b)).1
    · refine ⟨split Sum.inr a,fun b => ?_⟩
      simpa only [snd_join] using (u (join b b)).2

theorem Sigma2.union (hd : Sigma2 D) (he : Sigma2 E) : Sigma2 (D ∪ E) := by
  obtain ⟨R,m,h⟩ := hd
  obtain ⟨S,n,k⟩ := he
  refine ⟨take Sum.inl ⁻¹' R ∪ take Sum.inr ⁻¹' S,
    (m.preimage (take_measurable _)).union (n.preimage (take_measurable _)),fun x => ?_⟩
  simp only [mem_union,h,k,mem_preimage,take]
  constructor
  · rintro (⟨a,u⟩|⟨b,v⟩)
    · exact ⟨join a a,fun c => by rw [fst_join]; exact Or.inl (u _)⟩
    · exact ⟨join b b,fun c => by rw [snd_join]; exact Or.inr (v _)⟩
  · rintro ⟨a,u⟩
    by_cases t : ∀ b : Tape, (x,split Sum.inl a,b) ∈ R
    · exact Or.inl ⟨_,t⟩
    obtain ⟨b,hb⟩ := not_forall.mp t
    refine Or.inr ⟨split Sum.inr a,fun c => ?_⟩
    have l := u (join b c)
    rw [fst_join,snd_join] at l
    exact l.resolve_left hb

theorem borel_sigma (m : MeasurableSet D) : Sigma2 D :=
  ⟨Prod.fst ⁻¹' D,m.preimage measurable_fst,
   fun _ => ⟨fun h => ⟨default,fun _ => h⟩,fun ⟨_,h⟩ => h default⟩⟩

theorem borel_delta (m : MeasurableSet D) : Delta2 D :=
  ⟨borel_sigma m,borel_sigma m.compl⟩

theorem Delta2.compl (h : Delta2 D) : Delta2 Dᶜ :=
  ⟨h.2,by rw [compl_compl]; exact h.1⟩

theorem Delta2.preimage (h : Delta2 D) {f : Y → X} (hf : Measurable f) :
    Delta2 (f ⁻¹' D) := ⟨h.1.preimage hf,h.2.preimage hf⟩

theorem Delta2.inter (h : Delta2 D) (k : Delta2 E) : Delta2 (D ∩ E) :=
  ⟨h.1.inter k.1,by rw [compl_inter]; exact h.2.union k.2⟩

theorem Delta2.union (h : Delta2 D) (k : Delta2 E) : Delta2 (D ∪ E) :=
  ⟨h.1.union k.1,by rw [compl_union]; exact h.2.inter k.2⟩

theorem projection {S : Set (X × Tape)} (m : MeasurableSet S) :
    Delta2 (Prod.fst '' S) := by
  have eq (x : X) : x ∈ Prod.fst '' S ↔ ∃ t, (x,t) ∈ S := by
    constructor
    · rintro ⟨⟨a,t⟩,ht,rfl⟩
      exact ⟨t,ht⟩
    · exact fun ⟨t,ht⟩ => ⟨(x,t),ht,rfl⟩
  constructor
  · refine ⟨(fun p : X × Tape × Tape => (p.1,p.2.1)) ⁻¹' S,
      m.preimage (measurable_fst.prodMk measurable_snd.fst),fun x => ?_⟩
    rw [eq]
    exact ⟨fun ⟨t,h⟩ => ⟨t,fun _ => h⟩,fun ⟨t,h⟩ => ⟨t,h default⟩⟩
  · refine ⟨(fun p : X × Tape × Tape => (p.1,p.2.2)) ⁻¹' Sᶜ,
      m.compl.preimage (measurable_fst.prodMk measurable_snd.snd),fun x => ?_⟩
    rw [mem_compl_iff,eq,not_exists]
    exact ⟨fun h => ⟨default,h⟩,fun ⟨_,h⟩ => h⟩

theorem illfounded (e : List ℕ ≃ ℕ) : Delta2 (IF e) := by
  rw [IF,WF,compl_sdiff,union_comm]
  exact (borel_delta (valid_closed e).isOpen_compl.measurableSet).union
    (projection (branches_closed e).measurableSet)

def total (r : Tape) : Square := if h : r ∈ legal then output ⟨r,h⟩ else default

theorem total_borel : Measurable total :=
  Measurable.dite (g := fun _ => default) output_continuous.measurable
    measurable_const legal_measurable

theorem compare (e : List ℕ ≃ ℕ) {A : Set Square} (ha : Delta2 A) :
    Delta2 (winII (IF e) A) := by
  let D := source ⁻¹' IF e
  let E := total ⁻¹' A
  have d : Delta2 D := (illfounded e).preimage source_continuous.measurable
  have t : Delta2 E := ha.preimage total_borel
  have eq : winII (IF e) A = legal ∩ ((D ∩ E) ∪ (Dᶜ ∩ Eᶜ)) := by
    ext r
    rw [winII_iff]
    by_cases h : r ∈ legal
    · simp only [h,exists_true_left,mem_inter_iff,mem_union,mem_compl_iff,
        D,E,mem_preimage,total,dite_eq_left]
      tauto
    · simp [h]
  rw [eq]
  exact (borel_delta legal_measurable).inter ((d.inter t).union (d.compl.inter t.compl))

theorem both_games (e : List ℕ ≃ ℕ) {A : Set Square} (ha : Delta2 A) :
    @Delta2 _ (borel _) (game (IF e) A).payoff ∧
    @Delta2 _ (borel _) (game (IF e) Aᶜ).payoff := by
  have hm : @Measurable _ _ (borel _) _ raw := by
    have t := raw_continuous.borel_measurable
    rw [← BorelSpace.measurable_eq (α := Tape)] at t
    exact t
  let : MeasurableSpace (Descriptive.Tree.body full) := borel _
  have f := (compare e ha).compl.preimage (f := raw) hm
  have g := (compare e ha.compl).compl.preimage (f := raw) hm
  exact ⟨f,g⟩

end IU13B.Projective
