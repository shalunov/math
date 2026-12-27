import IU8101PSupport
open IU16410 IU823FO IU8111 Classical
open IU862.Native.Arithmetic IU862.Native.Iteration IU862.Native.Iteration.Raw
open IU862.Native.Bridge
noncomputable section
namespace IU8101.FO.Probability
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
set_option maxHeartbeats 4200000
set_option maxRecDepth 6100

variable {L G W : M.obj}

def block (M : Model.{u}) (G : M.obj) (j n : N M) :=
  Chart.part M (IU882.C M) fun z => ∀ i : N M, i < n → M.mem (slice M z i) (read M G (plus j i).v)

theorem block_spec (G : M.obj) (j n : N M) (z : M.obj) :
    M.mem z (block M G j n) ↔ M.mem z (IU882.C M) ∧
      ∀ i : N M, i < n → M.mem (slice M z i) (read M G (plus j i).v) := by
  apply Chart.part_spec
  apply D.allN
  have i := Num.norm (V.last (base M))
  exact (i.lt (Num.const _)).imp ((sliceV (V.root M).up i).mem ((V.const G).rd ((Num.const _).add i).v))

theorem vBlock (G : M.obj) {j n : Γ → N M} (a : Num A j) (b : Num A n) :
    V A (fun t => block M G (j t) (n t)) := by
  apply vPart (V.const _)
  apply D.allN
  have i := Num.norm (V.last A.up.up)
  exact (i.lt b.up.up.up).imp ((sliceV (V.last A.up).up i).mem ((V.const G).rd (a.up.up.up.add i).v))

theorem block_zero (G : M.obj) (j : N M) : block M G j 0 = IU882.C M :=
  M.ext _ _ fun _ => (block_spec _ _ _ _).trans (and_iff_left (fun i h => (lt0 i h).elim))

theorem block_succ (G : M.obj) (j n : N M) :
    block M G j (S n) = tile M (read M G j.v) (block M G (S j) n) := by
  apply M.ext
  intro z
  rw [block_spec,tile_spec,block_spec,dropRow,and_iff_right ((IU882.C_spec _).mpr ⟨_,rfl⟩)]
  apply and_congr_right
  intro h
  constructor
  · intro g
    have q := g 0 (ltS.mpr (zle _))
    rw [p0,slice_lead h] at q
    refine ⟨q,fun i b => ?_⟩
    have a := g (S i) (ss.mpr b)
    rw [ps,←sp,slice_drop h] at a
    exact a
  rintro ⟨q,a⟩ i l
  rcases casesN i with rfl|⟨i,rfl⟩
  · rwa [slice_lead h,p0]
  rw [slice_drop h,ps,←sp]
  exact a i (ss.mp l)

def weights (M : Model.{u}) (L G : M.obj) :=
  tab M M.omega fun i => read M (read M L i) (read M G i)

theorem weights_spec (L G : M.obj) :
    On M M.omega (weights M L G) ∧ ∀ i, M.mem i M.omega →
      read M (weights M L G) i = read M (read M L i) (read M G i) :=
  tab_spec _ (((V.const L).rd (V.root M)).rd ((V.const G).rd (V.root M)))

theorem weights_maps (s : Rows M L) (g : IU882.Maps M M.omega (ActualBorel M) G) :
    IU882.Maps M M.omega (NumberCuts M) (weights M L G) := by
  refine ⟨(weights_spec _ _).1,fun i h => ?_⟩
  rw [(weights_spec _ _).2 _ h]
  exact (s.2 ⟨i,h⟩).1.2 _ (g.2 _ h)

def prod (M : Model.{u}) (W : M.obj) (n : N M) :=
  FoldProduct M (NumberCuts M) (CutOne M) (CutOperator M true) W n

theorem prod_next (w : IU882.Maps M M.omega (NumberCuts M) W) (n : N M) :
    prod M W (S n) = CutMul M (prod M W n) (read M W n.v) := by
  unfold prod
  rw [fold_succ (numerical_product M) w,cutOperator_read true
    (fold_mem (numerical_product M) w n) (w.2 _ n.ok)]

theorem shifted_values (w : IU882.Maps M M.omega (NumberCuts M) W) (j : N M) :
    IU882.Maps M M.omega (NumberCuts M) (ShiftLawBank M W j) := by
  constructor
  · intro t
    rw [shiftLawBank_graph _ _ t]
    refine exists_congr fun x => and_congr_right fun h => ?_
    have e : asN M x = ⟨x,h⟩ := asN_v ⟨x,h⟩
    simp only [shiftLawBank_read W j ⟨x,h⟩,e]
  intro x h
  rw [shiftLawBank_read W j ⟨x,h⟩]
  exact w.2 _ (plus _ _).ok

theorem prod_front (w : IU882.Maps M M.omega (NumberCuts M) W) (j n : N M) :
    prod M (ShiftLawBank M W j) (S n) =
      CutMul M (read M W j.v) (prod M (ShiftLawBank M W (S j)) n) := by
  let P := fun i => prod M (ShiftLawBank M W j) (S i) =
      CutMul M (read M W j.v) (prod M (ShiftLawBank M W (S j)) i)
  have d : D (base M) (fun z => P (asN M z)) := by
    have i := Num.norm (V.root M)
    exact (vFoldProduct _ _ _ (V.const _) i.s).eq
      (vCutOp true (V.const _) (vFoldProduct _ _ _ (V.const _) i))
  have a := shifted_values w j
  have b := shifted_values w (S j)
  have z : P 0 := by
    unfold P
    rw [prod_next a,shiftLawBank_read,p0]
    unfold prod
    rw [fold_zero (numerical_product M) a,fold_zero (numerical_product M) b,
      cutMul_comm (cutOne_mem M) (w.2 _ j.ok)]
  have s (i : N M) (ih : P i) : P (S i) := by
    unfold P at *
    rw [prod_next a,ih,prod_next b,shiftLawBank_read,shiftLawBank_read,ps,sp]
    exact cut_mul_assoc (w.2 _ j.ok) (fold_mem (numerical_product M) b i) (w.2 _ (S (plus j i)).ok)
  exact D.ind (r:=P) d z s n

theorem block_product (ad : AD M) (s : Rows M L)
    (g : IU882.Maps M M.omega (ActualBorel M) G) (n : N M) :
    Native M (block M G 0 n) ∧ read M (joint M L) (block M G 0 n) = prod M (weights M L G) n := by
  let W := weights M L G
  have w := weights_maps s g
  let P := fun i : N M => ∀ j : N M, Native M (block M G j i) ∧
    read M (joint M (ShiftLawBank M L j)) (block M G j i) = prod M (ShiftLawBank M W j) i
  have d : D (base M) (fun z => P (asN M z)) := by
    apply D.allN
    have j := Num.norm (V.last (base M))
    have i := (Num.norm (V.root M)).up
    have e := vBlock G j i
    exact (e.mem (V.const _)).and (((vJoint (vShiftLawBank L j)).rd e).eq
      (vFoldProduct _ _ _ (vShiftLawBank W j) i))
  have z : P 0 := by
    intro j
    rw [block_zero]
    exact ⟨(actualBorel_sigma M).2.1,((s.shift j).law ad).2.2.1.trans
      (fold_zero (numerical_product M) (shifted_values w j)).symm⟩
  have a (i : N M) (ih : P i) : P (S i) := by
    intro j
    obtain ⟨u,b⟩ := ih (S j)
    rw [block_succ]
    refine ⟨tile_native (g.2 _ j.ok) u,?_⟩
    rw [tile_formula ad (s.shift j) (g.2 _ j.ok) u,shiftLawBank_read,p0,shiftLawBank_step,b,
      prod_front w]
    exact congrArg (fun c => CutMul M c _) ((weights_spec L G).2 _ j.ok).symm
  have b := D.ind (r:=P) d z a n 0
  rwa [shiftLawBank_zero s.coded.row_maps,shiftLawBank_zero w] at b

end IU8101.FO.Probability
