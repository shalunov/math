import IU1636HostTests

/-! The external universality minimum for zero-semigroup varieties,
including local failure, attainment and all shorter moving lists. -/
noncomputable section
namespace IU.Model1636.Hosts.Semi
open Steps Cardinal IU1632 IU1645 IU.Root.Ch17.JointGroups Boundary Order
open EastonGround LockedRows
open scoped Classical
variable {A : Type} [CompleteBooleanAlgebra A] {p r q : A} {E : Theory A} {H : Semi A}
variable {L : Ladder} {s : N → A} {f : Point A → Point A}

theorem tableAt_bit {i j : V} {ξ : N} {b : Bool} (hj : j ∈ inside L i ξ)
    (hb : q ≤ bit s ξ b) (U : Ultra A) (hu : U.holds q) :
    tableAt L s U j (tag L i) = b := by
  refine (intervalBitTable_on (tag L)
    (intervalDistinctTags_strictMono regular_lam nu_lt_lam L.ladder).injective
    L.ladder L.mono _ j i ξ ⟨hj.1,hj.2.le⟩).trans ?_
  cases b
  · exact decide_eq_false ((U.neg _).mp (U.up hb hu))
  · exact decide_eq_true (U.up hb hu)

theorem transport (R : Realization p E L s) (h : H.Laws p)
    (hr : r ≤ p) (hf : R.C.object.Embeds H r f)
    {d : Addresses} (hd : Function.Surjective d) :
    ∃ a, Recorded (H.diagram d) L r s a := by
  choose a ha using fun i => address hd (fun j => f (R.C.encode (R.t i j)))
  have img {q : A} {i x : V} (hx : q ≤ (a i).piece x) (n : Fin 9) :
      Bank.Image R.C f q (R.t i n) (row d x n) := ⟨R.covered i n,hx.trans (ha _ _ _)⟩
  refine ⟨a,?_,?_⟩
  · intro q hq i ξ b j hj hb x w hx hw
    have hqp := hq.trans hr
    have hx' := img hx
    have hw' := img hw
    have he (U : Ultra A) (hu : U.holds q) :
        assocPhi b (fun n => R.t j n U) (fun n => R.t (tag L i) n U) := by
      have ht := (R.realizes U).1 (hj.2.trans
        (intervalDistinctTags_above regular_lam nu_lt_lam L.ladder i (succ ξ)))
      rw [← tableAt_bit hj hb U hu]
      exact ht
    refine le_inf (le_inf (le_iInf fun n => (hx' n).has h hf hqp hq)
      (le_iInf fun n => (hw' n).has h hf hqp hq)) ?_
    cases b
    · exact ((hx' 0).prod (hw' 6) h hf hqp hq).eq (hx' 1) hf hq R.read he
    · simp only [assocPhi,ite_true] at he
      have hy := (hx' 7).prod (hw' 4) h hf hqp hq
      exact le_inf (le_inf (((hw' 2).prod (hx' 7) h hf hqp hq).eq (hw' 3) hf hq R.read
        (fun U hu => (he U hu).1))
        (((hx' 6).prod (hw' 4) h hf hqp hq).eq hy hf hq R.read (fun U hu => (he U hu).2.1)))
        (hy.eq ((hw' 5).prod (hx' 8) h hf hqp hq) hf hq R.read (fun U hu => (he U hu).2.2))
  · intro q hq i ξ j k hj hk hjk hb x z w hx hz hw
    have hqp := hq.trans hr
    have he (U : Ultra A) (hu : U.holds q) :
        assocPsi (fun n => R.t j n U) (fun n => R.t k n U) (fun n => R.t (tag L i) n U) := by
      apply (R.realizes U).2 hjk (hk.2.trans
        (intervalDistinctTags_above regular_lam nu_lt_lam L.ladder i (succ ξ)))
      intro a ha'
      exact tableAt_bit (b := false) ⟨hj.1.trans_le ha'.1,ha'.2.trans_lt hk.2⟩ hb U hu
    exact le_inf (((img hx 0).prod (img hw 5) h hf hqp hq).eq
      ((img hz 2).prod (img hw 5) h hf hqp hq) hf hq R.read (fun U hu => (he U hu).1))
      (((img hx 1).prod (img hw 4) h hf hqp hq).ne
        ((img hz 3).prod (img hw 4) h hf hqp hq) hf hq R.read (fun U hu => (he U hu).2))

variable {P : Type} [Preorder P] {F : Table P} {e : Roster}
local notation "B" => PosetRO P
local notation "D" => PosetRO (Pair F e)

theorem lower (hc : SparseSpectrum.ClosedBelow nu P) (hp : Protects P V nu)
    (hg : GuessTruth B L) (hcc : IU1635.CC (Pair F e) lam) (hw : FinalPower D nu theta)
    {E : Theory D} {p q : D} (hq : ⊥ < q) (hqp : q ≤ p) (h : Counter E q)
    {τ : Ordinal} (ht : τ < theta.ord) : ¬ (external E).Cover τ p := by
  rintro ⟨K,hK,hfit⟩
  obtain ⟨d,hd⟩ := address_book
  have suc : succ lam = theta := by rw [lam,theta,succ_aleph]; rfl
  have hsize : #τ.ToType ≤ lam := lt_succ_iff.mp (((mk_toType _).trans_lt
    (lt_ord.mp ht)).trans_eq suc.symm)
  refine interval_bound (p := q) hc hp hg hcc hw hsize (fun i => (K i).diagram d) ?_ ?_
  · intro i r hr
    exact exclude (H := K i) (hK i) d r (hr.trans hqp)
  · intro s
    obtain ⟨R⟩ := realize hq h L s
    obtain ⟨r,hr,hrq,i,f,hf⟩ := hfit q hq hqp R.C.object ⟨_,R.model⟩
    have hi : (K i).Laws p := hK i
    have hi' : (K i).Laws q := ⟨fun _ h => hi.ext _ (h.trans hqp),
      fun _ h => hi.mul_mem _ (h.trans hqp),fun _ h => hi.mul_congr _ (h.trans hqp),
      fun _ h => hi.assoc _ (h.trans hqp)⟩
    exact ⟨r,hr,hrq,i,transport R hi' hrq hf hd⟩

theorem exact_minimum (h : IU1635.Hyp lam theta nu) (hc : SparseSpectrum.ClosedBelow nu P)
    (hp : Protects P V nu) (hg : GuessTruth B L) (hs : #(Pair F e) ≤ theta)
    (hcc : IU1635.CC (Pair F e) lam) (hw : FinalPower D nu theta)
    (E : Theory D) (hn : ∀ p : D, ⊥ < p → ∃ q : D, ⊥ < q ∧ q ≤ p ∧ Counter E q) :
    (external E).Exact theta := by
  refine Problem.ofBounds (upper h (IU1635.ro_size h hs hcc) E) (fun _ ht p hp' => ?_)
  obtain ⟨q,hq,hqp,hq'⟩ := hn p hp'
  exact lower hc hp hg hcc hw hq hqp hq' ht

end IU.Model1636.Hosts.Semi
