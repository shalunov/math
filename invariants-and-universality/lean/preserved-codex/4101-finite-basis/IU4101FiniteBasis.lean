import IU4101ADRecoding
import IU4101Reverse

open IU16410 IU823FO IU4101ADRecoding Classical
noncomputable section
namespace IU4101FiniteBasis
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
set_option maxHeartbeats 3000000
set_option maxRecDepth 6000

local instance instModelMem (M : Model.{u}) : Membership M.obj M.obj :=
  IU4101ADRecoding.membership M

/-- A stored zero means no demand; successor k names the old raw test k.
    The word can have arbitrary length in the model's own omega. -/
def Test (B x : M.obj) (k : N M) :=
  k ≠ 0 → IU4102.row B (pred k).v x

def AllTests (B x : M.obj) (w : N M) :=
  ∀ i : N M, i < lo w → Test B x (look w i)

def Cell (X B : M.obj) (w : N M) (U : M.obj) :=
  ∀ x, M.mem x U ↔ M.mem x X ∧ AllTests B x w

def cell (X B : M.obj) (w : N M) :=
  pick M.empty (Cell X B w)

private theorem row_code {B k x : Γ → M.obj} (db : V A B) (dk : V A k) (dx : V A x) :
    D A (fun a => IU4102.row (B a) (k a) (x a)) := by
  apply D.congr (q:=fun a => IU4102.row (B a) (k a) (x a)) (p:=fun a =>
    ∃ U, M.atPair (B a) (k a) U ∧ M.mem (x a) U)
  · apply D.ex
    exact (((dk.up).ord (V.last A)).mem db.up).and (dx.up.mem (V.last A))
  · intro a
    unfold IU4102.row
    exact exists_congr fun U => and_congr_left' (val_iff (B a) (k a) U).symm

theorem test_code {B x : Γ → M.obj} (db : V A B) (dx : V A x)
    {k : Γ → N M} (dk : Num A k) :
    D A (fun a => Test (B a) (x a) (k a)) :=
  D.imp (dk.eq (Num.const 0)).neg (row_code db dk.pred.v dx)

theorem tests_code {B x : Γ → M.obj} (db : V A B) (dx : V A x)
    {w : Γ → N M} (dw : Num A w) :
    D A (fun a => AllTests (B a) (x a) (w a)) := by
  let i := Num.norm (V.last A)
  exact D.allN (D.imp (i.lt dw.up.lo) (test_code db.up dx.up (dw.up.look i)))

theorem cell_spec (X B : M.obj) (w : N M) : Cell X B w (cell X B w) := by
  obtain ⟨U,hU⟩ := sep X (tests_code (V.const B) (V.root M) (Num.const w))
  have e : cell X B w = U := pick_spec hU (fun V hV => M.ext _ _ fun x => (hV x).trans (hU x).symm)
  rwa [e]

theorem cell_code {X B : Γ → M.obj} (dX : V A X) (dB : V A B)
    {w : Γ → N M} (dw : Num A w) : V A (fun a => cell (X a) (B a) (w a)) := by
  apply V.pick (r:=fun a U => Cell (X a) (B a) (w a) U) (V.const M.empty)
  apply D.all
  apply D.iff
  · exact (V.last A.up).mem (V.last A).up
  · exact ((V.last A.up).mem dX.up.up).and
      (tests_code dB.up.up (V.last A.up) dw.up.up)

/-- Internal enumeration of the finite-meet cylinders. The graph proof
    uses original IU4102 pairs, rows and graph on the same model. -/
theorem actual_finite_basis (X B : M.obj) :
    ∃ C, IU4102.graph C (IU4102.el M.omega) (fun U => IU4102.sub U X) ∧
      ∀ w : N M, ∀ x, IU4102.row C w.v x ↔ M.mem x X ∧ AllTests B x w := by
  let i := Num.norm (V.root M)
  obtain ⟨C,hC⟩ := replace M.omega ((V.root M).ord (cell_code (V.const X) (V.const B) i))
  have ve (w : N M) (U : M.obj) : IU4102.val C w.v U ↔ U = cell X B w := by
    rw [val_iff]
    change M.mem (M.ordered w.v U) C ↔ U = cell X B w
    rw [hC]
    constructor
    · rintro ⟨x,_,p⟩
      obtain ⟨e,u⟩ := op_inj p
      rw [←e,asN_v] at u
      exact u
    · rintro rfl
      exact ⟨w.v,w.ok,by rw [asN_v]⟩
  refine ⟨C,⟨?_,?_⟩,?_⟩
  · intro p h
    obtain ⟨x,xw,e⟩ := (hC p).mp h
    let w : N M := ⟨x,xw⟩
    refine ⟨x,cell X B w,xw,fun z hz => ((cell_spec X B w z).mp hz).1,?_⟩
    apply (pair_iff _ _ _).mpr
    rw [e]
    change M.ordered w.v (cell X B (asN M w.v)) = M.ordered w.v (cell X B w)
    rw [asN_v]
  · intro x hx
    let w : N M := ⟨x,hx⟩
    exact ⟨cell X B w,ve w⟩
  · intro w x
    unfold IU4102.row
    simp only [ve,exists_eq_left]
    exact cell_spec X B w x

def singleWord (i : N M) := tab 1 (fun _ => S i)

theorem singleton_test (B x : M.obj) (i : N M) :
    AllTests B x (singleWord i) ↔ IU4102.row B i.v x := by
  let s : Fn M := fun _ => S i
  have hs : Inside s := graph_exists (Num.const _)
  have e (j : N M) (hj : j < lo (singleWord i)) : look (singleWord i) j = S i := by
    exact look_tab hs (show j < 1 by simpa [singleWord] using hj)
  constructor
  · intro g
    have h : (0 : N M) < lo (singleWord i) := by
      rw [singleWord,lo_tab]
      exact show (0 : N M) < S 0 from next _
    have q := g 0 h
    unfold Test at q
    rw [e 0 h,pred_s] at q
    exact q (sn i)
  · intro r j hj
    unfold Test
    rw [e j hj,pred_s]
    exact fun _ => r

/-- Same old cover/separation on the original raw carrier, with every
    original neighborhood represented unchanged by a singleton word. -/
theorem finite_basic_refinement {X B : M.obj} (b : IU4101.Basic M.omega X B) :
    ∃ C, IU4101.Basic M.omega X C ∧
      (∀ w : N M, ∀ x, IU4102.row C w.v x ↔ M.mem x X ∧ AllTests B x w) ∧
      ∀ i : N M, ∀ x, IU4102.row C (singleWord i).v x ↔ IU4102.row B i.v x := by
  obtain ⟨C,hC,rows⟩ := actual_finite_basis (M:=M) X B
  have single (i : N M) (x : M.obj) :
      IU4102.row C (singleWord i).v x ↔ IU4102.row B i.v x := by
    rw [rows,singleton_test]
    exact and_iff_right_of_imp (fun h => by
      obtain ⟨U,iu,xU⟩ := h
      exact (IU4103.typed b.1 iu).2 x xU)
  refine ⟨C,⟨hC,?_,?_⟩,rows,single⟩
  · intro x hx
    obtain ⟨i,hi,r⟩ := b.2.1 x hx
    let j : N M := ⟨i,hi⟩
    exact ⟨(singleWord j).v,(singleWord j).ok,(single j x).mpr r⟩
  · intro x y hx hy h
    exact b.2.2 x y hx hy fun i hi => by
      let j : N M := ⟨i,hi⟩
      exact (single j x).symm.trans ((h _ (singleWord j).ok).trans (single j y))

/-- Internally finite simultaneous demands can be put in one genuine
    enumerated cylinder. The blank is the entire raw space. -/
theorem empty_neighborhood (B x : M.obj) :
    AllTests B x (tab 0 (fun _ => 0)) := by
  intro i hi
  exact (lt0 i (by simpa using hi)).elim


private def padded (w i : N M) := if i < lo w then look w i else 0

private theorem padded_inside (w : N M) : Inside (padded w) := by
  let i := Num.norm (V.root M)
  apply graph_exists
  exact Num.cond (i.lt (Num.const _)) ((Num.const w).look i) (Num.const _)

/-- One actual internal numeral encoding the intersection of any two
    represented finite neighborhood tests (including nonstandard lengths). -/
def joinWord (u v : N M) :=
  tab (ev (plus (lo u) (lo v))) (interleave (padded u) (padded v))

theorem join_word_tests (B x : M.obj) (u v : N M) :
    AllTests B x (joinWord u v) ↔ AllTests B x u ∧ AllTests B x v := by
  let r := interleave (padded u) (padded v)
  let n := ev (plus (lo u) (lo v))
  have hr : Inside r := interleave_inside (padded_inside u) (padded_inside v)
  have e (i : N M) (hi : i < n) : look (joinWord u v) i = r i := look_tab hr hi
  have lu : lo (joinWord u v) = n := lo_tab _ _
  have one : (1 : N M) ≠ 0 := sn (0 : N M)
  constructor
  · intro g
    constructor
    · intro i hi
      have h : ev i < n := IU823FO.trans (next _) (evlt (tll hi (leP _ _)))
      have z := g (ev i) (lu.symm ▸ h)
      rw [e (ev i) h] at z
      simpa [r,interleave,div_even,padded,hi] using z
    · intro i hi
      have h : S (ev i) < n := evlt (tll hi (leQ _ _))
      have z := g (S (ev i)) (lu.symm ▸ h)
      rw [e (S (ev i)) h] at z
      simpa [r,interleave,div_odd,one,padded,hi] using z
  · rintro ⟨a,b⟩ i h
    have hi : i < n := lu ▸ h
    rw [e i hi]
    obtain ⟨j,rfl|rfl⟩ := parity i
    · have eq := interleave_even (padded u) (padded v) j
      change r (ev j) = padded u j at eq
      rw [eq]
      by_cases l : j < lo u
      · simpa [padded,l] using a j l
      · simp [padded,l,Test]
    · have eq := interleave_odd (padded u) (padded v) j
      change r (S (ev j)) = padded v j at eq
      rw [eq]
      by_cases l : j < lo v
      · simpa [padded,l] using b j l
      · simp [padded,l,Test]

/-- The actual raw finite-cylinder basis contains the whole product and
    is closed under two-fold intersections on the identical carrier. -/
theorem finite_basic_laws {X B : M.obj} (b : IU4101.Basic M.omega X B) :
    ∃ C, IU4101.Basic M.omega X C ∧
      (∀ w : N M, ∀ x, IU4102.row C w.v x ↔ M.mem x X ∧ AllTests B x w) ∧
      (∀ i : N M, ∀ x, IU4102.row C (singleWord i).v x ↔ IU4102.row B i.v x) ∧
      (∀ x, IU4102.row C (tab 0 (fun _ => 0)).v x ↔ M.mem x X) ∧
      ∀ u v : N M, ∀ x, IU4102.row C (joinWord u v).v x ↔
        IU4102.row C u.v x ∧ IU4102.row C v.v x := by
  obtain ⟨C,bC,r,s⟩ := finite_basic_refinement b
  refine ⟨C,bC,r,s,fun x => ?_,fun u v x => ?_⟩
  · rw [r]
    exact and_iff_left_of_imp (fun _ => empty_neighborhood _ _)
  · simp only [r,join_word_tests]
    exact ⟨fun ⟨h,a,b⟩ => ⟨⟨h,a⟩,h,b⟩,fun ⟨⟨h,a⟩,_,b⟩ => ⟨h,a,b⟩⟩


end IU4101FiniteBasis
