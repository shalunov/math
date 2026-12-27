import IU881HistoryLimit
open IU16410 IU823FO Classical
noncomputable section
namespace IU881.Freeze
open IU821FO IU862.Native.Arithmetic IU862.Native.Iteration IU862.Native.Iteration.Raw IU862.Native.Bridge
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 6200000
set_option maxRecDepth 6400
variable {G B μ ν E X Y Z F L R T U H : M.obj} {p x : Real M} {a n w k : N M} {Dset : M.obj}
         {Γ : Type u} {A : Ctx M Γ} {i j : Γ → N M} {y : Γ → Real M} {f g : Γ → M.obj}

structure BTest (M : Model.{u}) (P : Real M → Prop) : Prop where
  code : Region M P
  borel : M.mem (tapeSet M P) (ActualBorel M)

structure CutRails (M : Model.{u}) (L : Real M → M.obj) : Prop where
  code : ∀ {Γ : Type u} {A : Ctx M Γ} {y : Γ → Real M}, RV A y → V A (fun t => L (y t))
  cut : ∀ x, M.mem (L x) (NumberCuts M)
  test : ∀ q, M.mem (tapeSet M (fun x => cutHas (L x) q)) (ActualBorel M)

variable {P Q : Real M → Prop} {J : N M → Real M → Prop} {l r : Real M → M.obj}

theorem BTest.of_iff (a : BTest M P) (e : ∀ x, P x ↔ Q x) : BTest M Q :=
  (show P = Q from funext fun x => propext (e x)) ▸ a

theorem BTest.neg (a : BTest M P) : BTest M (fun x => ¬ P x) := by
  refine ⟨fun v => (a.code v).neg,?_⟩
  rw [neg_event a.code]
  exact (actualBorel_sigma _).2.2.1 _ a.borel

theorem BTest.conj (a : BTest M P) (b : BTest M Q) : BTest M (fun x => P x ∧ Q x) :=
  ⟨fun v => (a.code v).and (b.code v),borel_and a.code b.code a.borel b.borel⟩

theorem BTest.disj (a : BTest M P) (b : BTest M Q) : BTest M (fun x => P x ∨ Q x) :=
  (a.neg.conj b.neg).neg.of_iff (fun _ => by tauto)

theorem BTest.implies (a : BTest M P) (b : BTest M Q) : BTest M (fun x => P x → Q x) :=
  (a.conj b.neg).neg.of_iff (fun _ => by tauto)

theorem test_const (M : Model.{u}) (T : Prop) : BTest M (fun _ => T) := by
  have yes : BTest M (fun _ => True) :=
    ⟨fun {_} {A} {_} _ => (D.no A).neg.congr (fun _ => iff_of_true (fun h => h) trivial),event_true M⟩
  by_cases h : T
  · exact yes.of_iff fun _ => iff_of_true trivial h
  exact yes.neg.of_iff fun _ => iff_of_false (fun f => f trivial) h

theorem test_mem (h : M.mem X (ActualBorel M)) : BTest M (fun x => M.mem x.v X) :=
  ⟨fun v => v.v.mem (V.const _),event_mem_borel h⟩

theorem test_all (z : tapeSequence M J) (h : ∀ i, BTest M (J i)) :
    BTest M (fun x => ∀ i, J i x) :=
  ⟨by intro Γ A y v; apply D.allN; exact z (Num.norm (V.last A)) v.up,
    borel_all z (fun i => (h i).borel)⟩

theorem test_ex (z : tapeSequence M J) (h : ∀ i, BTest M (J i)) :
    BTest M (fun x => ∃ i, J i x) :=
  ⟨tape_ex z,roster_borel z (fun i => (h i).borel)⟩

theorem CutRails.has (a : CutRails M l) (q : QPos M) : BTest M (fun x => cutHas (l x) q) :=
  ⟨fun v => (V.const _).mem (a.code v),a.test q⟩

theorem fixedRails (c : M.mem X (NumberCuts M)) : CutRails M (fun _ => X) :=
  ⟨fun _ => V.const X,fun _ => c,fun q => (test_const M (cutHas X q)).borel⟩

theorem history_rails (d : HistoryData M) (a : N M) : CutRails M (historyQ d a) :=
  ⟨fun v => historyV d (Num.const _) v,history_cut d a,limit_price_borel d.e d.μ a false⟩

theorem CutRails.sub (a : CutRails M l) (b : CutRails M r) :
    BTest M (fun x => M.sub (l x) (r x)) := by
  let J := fun i : N M => fun x => cutHas (l x) (qRead M i.v) → cutHas (r x) (qRead M i.v)
  have z : tapeSequence M J := fun i v =>
    ((qReadV i.v).mem (a.code v)).imp ((qReadV i.v).mem (b.code v))
  apply (test_all z (fun _ => (a.has _).implies (b.has _))).of_iff
  intro x
  refine ⟨fun h t u => ?_,fun h _ => h _⟩
  have e := ((numerical_cut_spec _).mp (a.cut x)).1 _ u
  let q := qRead M t
  have k := h (cp q.num q.den)
  change cutHas _ (qRead M (qCode q)) → cutHas _ (qRead M (qCode q)) at k
  rwa [qRead_code,cutHas,cutHas,qCode_read e,imp_iff_right u] at k

theorem CutRails.eq (a : CutRails M l) (b : CutRails M r) :
    BTest M (fun x => l x = r x) :=
  ((a.sub b).conj (b.sub a)).of_iff fun _ =>
    ⟨fun h => eqSub h.1 h.2,fun h => by rw [h]; exact ⟨subId _,subId _⟩⟩

theorem CutRails.branch (t : BTest M P) (a : CutRails M l) (b : CutRails M r) :
    CutRails M (fun x => if P x then l x else r x) := by
  refine ⟨fun v => V.ite (t.code v) (a.code v) (b.code v),fun x => ?_,fun q => ?_⟩
  · split
    · exact a.cut x
    exact b.cut x
  apply BTest.borel
  exact ((t.conj (a.has q)).disj (t.neg.conj (b.has q))).of_iff (fun x => by
    by_cases h : P x <;> simp [h])

end IU881.Freeze
