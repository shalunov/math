import J821Category
import IU622Dense

open IU16410 IU823FO IU821FO
noncomputable section
namespace IU311Internal
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 1300000
set_option maxRecDepth 4800
variable {Γ : Type u} {A : Ctx M Γ}

def refineGood (B : Real M) (j w v : N M) : Prop :=
  Pre w (lo v) ∧ lo w < lo (lo v) ∧ Mark B j (hi v) ∧
    ∀ a : Real M, InCyl a (lo v) → InCyl a (hi v)

theorem goodExists {B : Real M} (h : Dense B) (j w : N M) :
    ∃ v, refineGood B j w v := by
  obtain ⟨a,aw,t,mt,at'⟩ := h j w
  let n := S (plus (lo w) (lo t))
  have hn : lo w < n := llt (leP _ _) (next _)
  have ht : lo t ≤ n := ll (leQ _ _) (.inr (next _))
  let v := put w (Cyl a n)
  obtain ⟨hv,ev⟩ := through aw hn
  refine ⟨cp v t,?_⟩
  rw [refineGood,lo_cp,hi_cp]
  refine ⟨prePut _ _, by rwa [ev], mt, ?_⟩
  intro b hb
  have ht' : lo t ≤ lo v := by rw [ev]; exact ht
  exact at'.transfer ((hv.same hb).mono ht')

theorem dRefineGood (B : Real M) {j w v : Γ → N M}
    (hj : Num A j) (hw : Num A w) (hv : Num A v) :
    D A (fun a => refineGood B (j a) (w a) (v a)) := by
  unfold refineGood
  jl

def nextDense (B : Real M) (j w : N M) : N M :=
  lo (IU622F.least (refineGood B j w))

theorem nextDense_num (B : Real M) {j w : Γ → N M} (hj : Num A j) (hw : Num A w) :
    Num A (fun a => nextDense B (j a) (w a)) := by
  unfold nextDense
  have dd : D A.up (fun a => refineGood B (j a.1) (w a.1) (asN M a.2)) :=
    dRefineGood (A:=A.up) B hj.up hw.up (Num.norm (V.last A))
  exact (IU622F.numLeast dd).lo

theorem nextDense_step (B : Real M) : Step (nextDense B) :=
  fun hj hw => nextDense_num B hj hw

theorem nextDense_spec {B : Real M} (h : Dense B) (j w : N M) :
    Pre w (nextDense B j w) ∧ lo w < lo (nextDense B j w) ∧
      ∀ a : Real M, InCyl a (nextDense B j w) → OpenAt B j a := by
  obtain ⟨p,q,t,k⟩ := (IU622F.least_spec
    (dRefineGood B (Num.const j) (Num.const w) (Num.norm (V.root M))) (goodExists h j w)).1
  exact ⟨p,q,fun a ha => ⟨_,t,k _ ha⟩⟩

/-- Every internally coded countable dense-open bank meets every
cylinder. Its fusion limit is one internal real, also in nonstandard
models. No external countable selection, AF, or determinacy is used. -/
theorem dense_meets_word {B : Real M} (h : Dense B) (w : N M) :
    ∃ a : Real M, InCyl a w ∧ AllOpen B a := by
  let s := iter w (nextDense B)
  have step : Step (nextDense B) := nextDense_step B
  have ins : Inside s := by
    apply graph_exists
    unfold s
    apply Num.iter (Num.const _) (Num.norm (V.root _))
    apply step <;> fo
  have eq₀ : s 0 = w := iter_zero _ step
  have eqS (j : N M) : s (S j) = nextDense B j (s j) := iter_succ _ step _
  have ch : Chain s := by
    refine ⟨ins,?_,?_⟩
    · intro j
      rw [eqS]
      exact (nextDense_spec h _ _).2.1
    · intro j
      rw [eqS]
      exact (nextDense_spec h _ _).1
  have it : Inside (lim s) := by
    obtain ⟨_,e⟩ := ch.internal.repr
    rw [e]
    apply graph_exists
    unfold lim
    fw
  have all (j : N M) : InCyl (tape (lim s)) (s j) :=
    fun i hi => (it.bit_tape i).trans (congrArg bool (ch.readout hi))
  refine ⟨tape (lim s),eq₀ ▸ all 0,?_⟩
  intro j
  exact (nextDense_spec h j (s j)).2.2 _ (eqS j ▸ all (S j))

end IU311Internal

#print axioms IU311Internal.dense_meets_word
