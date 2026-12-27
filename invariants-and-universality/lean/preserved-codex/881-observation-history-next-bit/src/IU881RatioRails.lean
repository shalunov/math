import IU881RailEvents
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

variable {l r : Real M → M.obj}

theorem pair_test (a : CutRails M l) (b : CutRails M r) (prod : Bool) (q : QPos M) :
    BTest M (fun x => ∃ u v : QPos M,
      cutHas (l x) u ∧ cutHas (r x) v ∧ QLt q (qOp prod u v)) := by
  let T := fun (i j : N M) (x : Real M) => cutHas (l x) (qRead M i.v) ∧
    cutHas (r x) (qRead M j.v) ∧ QLt q (qOp prod (qRead M i.v) (qRead M j.v))
  have z {Γ : Type u} {A : Ctx M Γ} {i j : Γ → N M} {y : Γ → Real M}
      (u : Num A i) (v : Num A j) (w : RV A y) : D A (fun t => T (i t) (j t) (y t)) :=
    ((qReadV u.v).mem (a.code w)).and (((qReadV v.v).mem (b.code w)).and
      ((dQOpLt prod (V.const (qCode q)) u.v v.v).congr fun _ => by rw [qRead_code]))
  have s : tapeSequence M (fun i x => ∃ j, T i j x) := by
    intro Γ A i y v w
    apply D.exN
    exact z v.up (Num.norm (V.last _)) w.up
  have t (i) : BTest M (fun x => ∃ j, T i j x) :=
    test_ex (J:=T i) (fun v w => z (Num.const _) v w)
      (fun j => (a.has _).conj ((b.has _).conj (test_const M _)))
  apply (test_ex s t).of_iff
  intro x
  constructor
  · rintro ⟨i,j,h⟩
    exact ⟨_,_,h⟩
  rintro ⟨u,v,h⟩
  refine ⟨cp u.num u.den,cp v.num v.den,?_⟩
  change cutHas _ (qRead M (qCode u)) ∧ cutHas _ (qRead M (qCode v)) ∧
    QLt q (qOp prod (qRead M (qCode u)) (qRead M (qCode v)))
  rwa [qRead_code,qRead_code]

theorem CutRails.add (a : CutRails M l) (b : CutRails M r) :
    CutRails M (fun x => CutAdd M (l x) (r x)) := by
  refine ⟨fun v => vCutOp false (a.code v) (b.code v),fun x => cutAdd_mem (a.cut x) (b.cut x),fun q => ?_⟩
  apply BTest.borel
  exact ((a.has q).disj ((b.has q).disj (pair_test a b false q))).of_iff
    (fun x => (cutAdd_has (a.cut x) (b.cut x) q).symm)

theorem CutRails.mul (a : CutRails M l) (b : CutRails M r) :
    CutRails M (fun x => CutMul M (l x) (r x)) := by
  refine ⟨fun v => vCutOp true (a.code v) (b.code v),fun x => cutMul_mem (a.cut x) (b.cut x),fun q => ?_⟩
  apply BTest.borel
  exact (pair_test a b true q).of_iff (fun x => (cutMul_has (a.cut x) (b.cut x) q).symm)

theorem ratio_threshold (z : M.mem X (NumberCuts M)) (Y : M.obj) (q : QPos M) :
    cutHas (ratio M X Y) q ↔ X ≠ M.empty ∧ ∃ i : N M,
      QLt q (qRead M i.v) ∧ M.sub (CutMul M X (RationalCut M (qRead M i.v))) Y := by
  constructor
  · intro h
    have a : X ≠ M.empty := by
      intro u
      rw [ratio,ite_eq_left u] at h
      exact M.empty_spec _ h
    obtain ⟨r,c,p,b⟩ := (ratio_mem a Y _).mp h
    obtain ⟨u,y,v⟩ := numerical_cut_round c b
    refine ⟨a,cp u.num u.den,?_⟩
    change QLt q (qRead M (qCode u)) ∧ M.sub (CutMul M X (RationalCut M (qRead M (qCode u)))) Y
    rw [qRead_code]
    exact ⟨v,subChain (cut_left_scale_mono z (rationalCut_mem _) c (rational_cut_below_positive c y)) p⟩
  rintro ⟨u,i,v,w⟩
  exact (ratio_mem u _ _).mpr ⟨_,rationalCut_mem _,w,(rationalCut_has _ _).mpr v⟩

theorem CutRails.quot (a : CutRails M l) (b : CutRails M r) :
    CutRails M (fun x => ratio M (l x) (r x)) := by
  refine ⟨fun v => ratioV (a.code v) (b.code v),fun _ => ratio_cut _ _ _,fun q => ?_⟩
  let J := fun i : N M => fun x => QLt q (qRead M i.v) ∧
    M.sub (CutMul M (l x) (RationalCut M (qRead M i.v))) (r x)
  have z : tapeSequence M J := fun i v =>
    ((dObjQLt (V.const (qCode q)) i.v).congr (fun _ => by rw [qRead_code])).and
      (dsub (vCutOp true (a.code v) (vRationalCutRead i.v)) (b.code v))
  have h (i) : BTest M (J i) :=
    (test_const M _).conj ((a.mul (fixedRails (rationalCut_mem _))).sub b)
  apply BTest.borel
  exact (((a.eq (fixedRails (numerical_zero M))).neg).conj (test_ex z h)).of_iff
    (fun x => (ratio_threshold (a.cut x) (r x) q).symm)

end IU881.Freeze
