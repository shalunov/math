import D8111Sigma

/-! On both actual charts, intersection over internal sigma families
is equivalent to the single-real, unique-evaluation presentation. -/
open IU16410 IU823FO IU821FO IU8111
noncomputable section
namespace IU8111DC
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 1100000
set_option maxRecDepth 4300
variable {Γ : Type u} {A : Ctx M Γ} {C : Chart M}
variable {i j k : Γ → N M} {x y : Γ → Real M} {s t : Γ → Fn M}
variable {a b e : Γ → M.obj}

variable (B : Basis C)
theorem internal_sigma (dc : DC M) : ∃ S, C.Sigma S ∧
    ∀ E, M.mem E S ↔ M.sub E C.box ∧ Coded B (C.test E) := by
  have d : D (base M) (fun E => ∃ r, Tracks B E r) := by
    apply D.exR
    exact tracksD B (V.root M).up (RV.view (V.last _))
  obtain ⟨S,m⟩ := sep (M.power C.box) d
  have g (E) : M.mem E S ↔ M.sub E C.box ∧ Coded B (C.test E) :=
    (m E).trans (and_congr (M.power_spec _ _) (tracks_iff B E))
  have get (E) (h : C.Has S E) := ((g E).mp h.2).2
  refine ⟨S,?_,g⟩
  constructor
  · exact fun E t o => (g E).mpr ⟨t,coded_open B dc E o⟩
  · exact fun E t H u f => (g H).mpr ⟨u,coded_congr B (coded_neg B (get E t)) f⟩
  · exact fun E H t u K v f => (g K).mpr ⟨v,coded_congr B (coded_and B (get E t) (get H u)) f⟩
  intro G t E u f
  let P := fun (i : N M) z => M.mem z (read M G i.v)
  have dp : FamilyD P := fun n a => a.mem ((V.const G).rd n.v)
  exact (g E).mpr ⟨u,coded_congr B (coded_union B dc dp (fun i => get _ (t i))) f⟩

theorem extract (dc : DC M) {P : C.X → Prop} (p : C.Borel P) : Coded B P := by
  obtain ⟨S,h,v⟩ := internal_sigma B dc
  obtain ⟨E,m,g⟩ := p S h
  exact coded_congr B (((v E).mp m.2).2) (fun x => (g x).symm)

theorem member_sigma (r : Real M) (h : Well r) {Sg : M.obj} (σ : C.Sigma Sg) (w : N M) :
    M.mem (column B r w) Sg := by
  apply h.induct (P:=fun i => M.mem (column B r i) Sg) _ _ w
  · exact (columnD B (RV.const r) (Num.norm (V.root M))).mem (V.const Sg)
  intro t ih
  let l := tag r t
  have val (x : C.X) : C.test (column B r t) x ↔
      gate B (C.addr x) l t (low B r (C.addr x)) (low B r (C.addr x)) :=
    (column_test B r t x).trans (recurse B r _ h t)
  by_cases u : lo l = 0
  · obtain ⟨G,g⟩ := seq_exists M (f:=fun i => column B r (child t i))
      (columnD B (RV.const r) (childD (Num.const t) (Num.norm (V.root M))))
    refine σ.union G ?_ _ (column_sub B r t) ?_
    · intro i
      rw [g]
      exact ⟨column_sub B r _,ih i (.inl u)⟩
    intro x
    rw [val]
    have n : (0 : N M) ≠ 1 := Ne.symm (sn 0)
    simp only [gate,n,u,ne_eq,not_true_eq_false,false_and,or_false,true_and,g,column_test]
  by_cases v : lo l = 1
  · apply σ.negate _ ⟨column_sub B r (child t 0),ih 0 (.inr ⟨v,rfl⟩)⟩ _ (column_sub B r t)
    intro x
    rw [val,column_test]
    simp only [gate,sn (0 : N M),show (1 : N M) = S 0 from rfl,v,ne_eq,not_true_eq_false,false_and,or_false,true_and,false_or,and_false]
  apply σ.opens _ (column_sub B r t)
  have e : C.test (column B r t) = (fun x => CylTest B (C.addr x) (hi l)) := by
    funext x
    apply propext
    rw [val]
    simp only [gate,u,v,ne_eq,not_false_eq_true,true_and,false_and,false_or]
  rw [e]
  exact cylinder_open B _

theorem to_borel {P : C.X → Prop} (p : Coded B P) : C.Borel P := by
  obtain ⟨r,h,e⟩ := p
  intro S σ
  exact ⟨column B r (nilW M),⟨column_sub B r _,member_sigma B r h σ _⟩,
    fun x => (column_test B r _ x).trans (e x).symm⟩

def HasEvaluation (P : C.X → Prop) :=
  ∃ r : Real M, Well r ∧ ∃ G : M.obj, Evaluation B r G ∧
    (∀ H, Evaluation B r H → H = G) ∧
    ∀ x, C.test (read M G (nilW M).v) x ↔ P x

theorem coded_iff_evaluation (P : C.X → Prop) :
    Coded B P ↔ HasEvaluation B P := by
  constructor
  · rintro ⟨r,h,e⟩
    refine ⟨r,h,values B r,evaluation_exists B r h,fun _ d => evaluation_unique B r h d,fun x => ?_⟩
    rw [(values_spec B r).2,column_test]
    exact (e x).symm
  rintro ⟨r,h,G,g,_,t⟩
  refine ⟨r,h,fun x => ?_⟩
  have u := t x
  rw [value_eq B r h g,column_test] at u
  exact u.symm

theorem evaluation_iff_borel (dc : DC M) (P : C.X → Prop) :
    C.Borel P ↔ HasEvaluation B P :=
  (Iff.intro (extract B dc) (to_borel B)).trans (coded_iff_evaluation B P)

theorem plays_codes (dc : DC M) (P : Plays M → Prop) :
    (plays M).Borel P ↔ HasEvaluation (playBasis M) P :=
  evaluation_iff_borel (playBasis M) dc P
theorem triple_codes (dc : DC M) (P : Triple M → Prop) :
    (triple M).Borel P ↔ HasEvaluation (tripleBasis M) P :=
  evaluation_iff_borel (tripleBasis M) dc P
theorem coded_witnesses (dc : DC M) (F : M.obj) (p : BorelIncidence M F) :
    HasEvaluation (tripleBasis M) (Witnesses M F) :=
  (triple_codes dc _).mp (witnesses_borel F p)

end IU8111DC
