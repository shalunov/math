import IU881FoldIntegral
open IU16410 IU823FO Classical
noncomputable section
namespace IU881.Freeze.Block.Fourier
open IU862.Native.Arithmetic hiding add_assoc mul_add mul_zero mul_comm mul_assoc
open IU862.Native.Iteration IU862.Native.Iteration.Raw IU862.Native.Bridge
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 6200000
set_option maxRecDepth 6400
variable {G B μ ν E X Y Z F L R T U H : M.obj} {p x : Real M} {a n w k : N M} {Dset : M.obj}
         {Γ : Type u} {A : Ctx M Γ} {i j : Γ → N M} {y : Γ → Real M} {f g : Γ → M.obj}
variable (d : HistoryData M) {b : N M}
variable {W P Q : Real M → M.obj}
open IU222FO.CertifiedRecoding
variable {l : N M} {c : N M} {m : Nat} {z : Real M}
open IU821FO (pow pow_pos stretch stretchD stretch_zero stretch_s)
local infixl:70 " *ₘ " => IU862.Native.Arithmetic.times
local infixl:65 " +ₘ " => plus
open IU821FO (Level extend InCyl Cyl cyl_eq own)
variable {β r s : Nat} {u v : N M}
open IU821FO (cylD)
open IU821FO (agreeCyl unword unword_cyl)
variable {objs : N M → M.obj} {meas : M.obj → M.obj}
variable {Φ : N M → Real M → M.obj}
variable {s₁ s₂ s₃ s₄ δ ε : SR M} {Ψ : N M → Real M → M.obj}
variable {J K L₁ L₂ : N M → SR M}
variable {r₁ r₂ : SR M}
variable {Z₁ Z₂ : N M → Real M → M.obj}

theorem amount_empty (d : NativeFair M μ) : amount M μ M.empty = 0 := by
  rw [amount,d.1.2.1,cv_zero]

theorem amount_full (d : NativeFair M μ) (e : M.mem E (ActualBorel M)) :
    fullEvent M μ E ↔ amount M μ E = 1 := by
  constructor
  · intro t; rw [amount,t.2,cv_one]
  intro t; refine ⟨e,?_⟩
  rw [← cv_raw ((raw_add d).unit e),show cutVal M _ = 1 from t]; rfl

theorem order_limit (d : NativeFair M μ) (e : M.mem E (ActualBorel M))
    (b : IU882.Maps M M.omega (ActualBorel M) F) (h : Increasing M F)
    (g : ∀ x, M.mem x E ↔ ∃ i : N M, M.mem x (IU823FO.read M F i.v))
    (t : ∀ i : N M, amount M μ (IU823FO.read M F i.v) ≤ δ) : amount M μ E ≤ δ := by
  apply scale_vanish (δ:=1) zero_le_one
  intro n
  obtain ⟨i,z⟩ := tail_small d e b h g n
  have u := b.2 _ i.ok
  rw [amount_split d e u (fun x v => (g x).mpr ⟨i,v⟩)]
  have y : amount M μ (ClopenDiff M E (IU823FO.read M F i.v)) ≤ density n := by
    rw [amount,← from_order (cutVal_nonnegative _) (step_nonnegative _),
      cv_raw ((raw_add d).unit (borel_diff_two e u))]
    exact z
  have := t i
  grind only

theorem bounded_ordinal (r : SR M) (h : 0 ≤ r) : ∃ i : N M, r ≤ ordVal i := by
  obtain ⟨q,y⟩ := r.pos.bound
  refine ⟨S q.num,(from_order h (ord_nonneg _)).mp ?_⟩
  change M.sub r.pos.v (gridCut 0 (S q.num))
  rw [grid_next]
  apply subChain y (rat_mono _)
  change q.num *ₘ pow 0 < S q.num *ₘ q.den
  rw [pow_zero,IU862.Native.Arithmetic.mul_one,succ_mul]
  have v := mul_strict_of_pos_right q.den_pos (next q.num)
  rw [succ_mul] at v
  have w : q.num *ₘ 1 ≤ q.num *ₘ q.den := by
    rcases (show (1 : N M) ≤ q.den from Sle.mpr q.den_pos) with eq|a
    · rw [eq]; exact refl _
    exact .inr (mul_strict_of_pos_left q.num_pos a)
  rw [IU862.Native.Arithmetic.mul_one] at w
  exact llt w v

def boundedPath (Z : N M → Real M → M.obj) (i : N M) (x : Real M) :=
  ∀ n, fold n (sequenceAt Z x) ≤ ordVal i

theorem path_test (g : Process M Z₁) (i : N M) : BTest M (boundedPath Z₁ i) :=
  test_all (J:=fun n x => fold n (sequenceAt Z₁ x) ≤ ordVal i)
    (fun t v => (g.valueV t v).le (SV.const _)) (fun n => g.cut_test n (ord_nonneg _))

theorem Process.tight (d : NativeFair M μ) (g : Process M Z₁) (f : fullEvent M μ U)
    (t : ∀ x : Real M, M.mem x.v U → CutSummable M (fun i => Z₁ i x)) (k : N M) :
    ∃ i : N M, ∃ E, M.mem E (ActualBorel M) ∧ 1 ≤ amount M μ E + density k ∧
      ∀ x : Real M, M.mem x.v E → boundedPath Z₁ i x := by
  let C (i : N M) := TapeMeet M U (tapeSet M (boundedPath Z₁ i))
  have v : V (base M) (fun a => C (asN M a)) := by
    apply vTapeMeet (V.const _)
    apply vcut (V.const _)
    apply D.allN
    exact (g.valueV (Num.norm (V.last _)) (RV.view (V.last (base M))).up).le
      (ordV (Num.norm (V.root M)).up.up)
  have w := word_table v (fun i => borel_meet f.1 (path_test g i).borel)
  have inc : Increasing M (wordGraph M C) := by
    intro i j l x
    rw [w.2,w.2,tapeMeet_spec,tapeMeet_spec,tapeSet_mem (path_test g i).code,
      tapeSet_mem (path_test g j).code]
    exact fun a => ⟨a.1,a.2.1,fun n => (a.2.2 n).trans (ord_mono l)⟩
  have cover (x : M.obj) : M.mem x U ↔ ∃ i : N M, M.mem x (IU823FO.read M (wordGraph M C) i.v) := by
    constructor
    · intro e
      obtain ⟨x,rfl⟩ := (IU882.C_spec _).mp (((actualBorel_spec _).mp f.1).1 _ e)
      obtain ⟨b,p⟩ := (g.summable x).mp (t x e)
      obtain ⟨i,r⟩ := bounded_ordinal b (by have y := p 0; rw [fold_zero (g.seq x).1] at y; exact y)
      refine ⟨i,?_⟩
      rw [w.2,tapeMeet_spec,tapeSet_real (path_test g i).code]
      exact ⟨e,fun n => (p n).trans r⟩
    rintro ⟨i,p⟩
    rw [w.2,tapeMeet_spec] at p; exact p.1
  obtain ⟨i,y⟩ := tail_small d f.1 w.1 inc cover k
  rw [w.2] at y
  have u : M.mem (C i) (ActualBorel M) := borel_meet f.1 (path_test g i).borel
  refine ⟨i,C i,u,?_,fun x z => (tapeSet_real (path_test g i).code x).mp ((tapeMeet_spec _ _ _).mp z).2⟩
  have a := amount_split d f.1 u (fun _ p => ((tapeMeet_spec _ _ _).mp p).1)
  have b : amount M μ (ClopenDiff M U (C i)) ≤ density k := by
    rw [amount,← from_order (cutVal_nonnegative _) (step_nonnegative _),
      cv_raw ((raw_add d).unit (borel_diff_two f.1 u))]
    exact y
  rw [(amount_full d f.1).mp f] at a
  grind only
end IU881.Freeze.Block.Fourier
