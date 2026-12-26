import IU1636Trace

/-! Relative ccc for the actual dependent extension. A failure of local
countable reduction gives a descending sequence of bases of length ω₁,
and then an uncountable antichain of finite instructions. -/
noncomputable section
namespace IU.Model1636.Steps
open Cardinal EastonGround IU1631 IU1632 IU1633 DeltaCount
open scoped Classical
variable {P : Type} [Preorder P] {F : Table P} {e : Roster}
local notation "B" => PosetRO P
local notation "D" => PosetRO (Pair F e)

namespace Pair
theorem compatible (p q : Pair F e) (hb : q.base ≤ p.base) (h : p.data.pos = q.data.pos)
    (ha : ∀ a b c, (a,b) ∈ p.data.bits → (a,c) ∈ q.data.bits → b = c) :
    ∃ r, r ≤ p ∧ r ≤ q := by
  classical
  let d : Record (Fin 2) lam := ⟨p.data.bits ∪ q.data.bits, p.data.pos, p.data.neg ∪ q.data.neg⟩
  have h₁ : d ≤ p.data := ⟨Finset.subset_union_left, Finset.Subset.refl _, Finset.subset_union_left⟩
  have h₂ : d ≤ q.data := ⟨Finset.subset_union_right, h.ge, Finset.subset_union_right⟩
  refine ⟨⟨q.base,d, ?_, ?_, ?_⟩, ⟨hb,h₁⟩, ⟨le_rfl,h₂⟩⟩
  · intro a b c hb hc
    rcases Finset.mem_union.mp hb with hb|hb <;> rcases Finset.mem_union.mp hc with hc|hc
    · exact p.func a b c hb hc
    · exact ha a b c hb hc
    · exact (ha a c b hc hb).symm
    · exact q.func a b c hb hc
  · intro n m t ht
    rcases Finset.mem_union.mp ht with ht|ht
    · obtain ⟨a,hu,hw⟩ := p.past n m t ht
      exact ⟨a,(condition_mono hb).trans hu,hw.mono h₁⟩
    · obtain ⟨a,hu,hw⟩ := q.past n m t ht
      exact ⟨a,hu,hw.mono h₂⟩
  · intro n m t c ht hc
    rcases Finset.mem_union.mp ht with ht|ht
    · exact (p.apart n m t c ht hc).mono h₁.1
    · exact (q.apart n m t c ht (h ▸ (show _ ∈ p.data.pos from hc))).mono h₂.1

/-- A descending base does not admit an ω₁-antichain above it.
The finite assignment argument follows IU1633.finite_ccc. -/
theorem related (f : Stage nu → Pair F e)
    (hm : ∀ i j, i < j → (f j).base ≤ (f i).base) :
    ∃ i j, i < j ∧ SparseNames.Compatible (f i) (f j) := by
  by_contra hn
  let bits (i : Stage nu) : IU1637Cohen.Cond ℵ₀ (Labels × ℕ) :=
    ⟨↑(f i).data.bits, fun {a b c} => (f i).func a b c,
      ((f i).data.bits.finite_toSet.image _).lt_aleph0⟩
  have hcc := IU1637Cohen.chainCondition (X := Labels × ℕ) isRegular_aleph0
    (powerlt_aleph0 le_rfl).le
  have hc : Countable (Stage nu) := by
    let pos (i : Stage nu) := (f i).data.pos
    apply Set.Countable.of_preimage_singleton (f := pos)
    intro d
    let T := pos ⁻¹' {d}
    let g (i : T) := bits i.val
    have unique (i j : T) (h : SparseNames.Compatible (g i) (g j)) : i = j := by
      obtain ⟨r,hr,hq⟩ := h
      have he : (f i).data.pos = (f j).data.pos :=
        (show pos i = d from i.property).trans (show pos j = d from j.property).symm
      apply Subtype.ext
      rcases lt_trichotomy i.val j.val with hi|hi|hi
      · exact (hn ⟨i,j,hi,compatible _ _ (hm _ _ hi) he
          (fun _ _ _ a b => r.functional (hr a) (hq b))⟩).elim
      · exact hi
      · exact (hn ⟨j,i,hi,compatible _ _ (hm _ _ hi) he.symm
          (fun _ _ _ a b => r.functional (hq a) (hr b))⟩).elim
    have inj : Function.Injective g := fun i j h => unique i j ⟨g i,le_rfl,h.le⟩
    have hs := hcc (Set.range g) (by
      rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩ hne h
      exact hne (congrArg g (unique i j h)))
    rw [mk_range_eq _ inj] at hs
    exact le_aleph0_iff_set_countable.1 (Order.lt_succ_iff.1 hs)
  exact aleph0_lt_aleph_one.not_ge ((mk_ord_toType nu).symm.trans_le (mk_le_aleph0_iff.mpr hc))

end Pair

theorem narrow (hc : SparseSpectrum.ClosedBelow nu P) (p : P)
    (b : D) (U : Pair F e → Prop)
    (hd : ∀ q : Pair F e, condition q ≤ b → ∃ r ≤ q, U r) :
    ∃ q ≤ p, ∃ s : Set (Pair F e), s.Countable ∧ (∀ r ∈ s, q ≤ r.base ∧ U r) ∧
      pull F e (condition q) ⊓ b ≤ ⨆ r : s, condition r.val := by
  classical
  by_contra hn
  let Next (i : Stage nu) (a : ∀ j : Stage nu, j < i → Pair F e) (r : Pair F e) :=
    r.base ≤ p ∧ U r ∧ ∀ j (hj : j < i), r.base ≤ (a j hj).base ∧
      ¬ SparseNames.Compatible (a j hj) r
  let select (i : Stage nu) (a : ∀ j : Stage nu, j < i → Pair F e) :=
    if h : ∃ r, Next i a r then Classical.choose h else Pair.empty F e p
  let f : Stage nu → Pair F e := wellFounded_lt.fix select
  have inv (i : Stage nu) : Next i (fun j _ => f j) (f i) := by
    induction i using (wellFounded_lt (α := Stage nu)).induction with
    | h i ih =>
      let J := Set.Iio i
      let v (j : J) := f j
      have hs : #J < nu := stage_initial_small i
      have hm : Antitone (fun j : J => (v j).base) := by
        intro x y hxy
        rcases hxy.eq_or_lt with rfl|h
        · exact le_rfl
        · exact ((ih y y.property).2.2 x h).1
      obtain ⟨q,hq,hv⟩ := lowerBound_below_wellOrder hc hs
        (fun j : J => (v j).base) hm (fun j => (ih j j.property).1)
      have hcnt : (Set.range v).Countable :=
        le_aleph0_iff_set_countable.mp (mk_range_le.trans (lt_aleph_one_iff.mp hs))
      let C := ⨆ r : Set.range v, condition r.val
      have hbad : ¬ pull F e (condition q) ⊓ b ≤ C := by
        intro ht
        refine hn ⟨q,hq,Set.range v,hcnt,?_,ht⟩
        rintro _ ⟨j,rfl⟩
        exact ⟨hv j,(ih j j.property).2.1⟩
      obtain ⟨t,ht⟩ := exists_below (show (pull F e (condition q) ⊓ b) ⊓ Cᶜ ≠ ⊥ by
        intro he
        exact hbad (le_compl_iff_disjoint_right.mpr (disjoint_iff.mpr he) |>.trans_eq (compl_compl C)))
      obtain ⟨u,hu,huq⟩ := refine_principal
        ((pull_iff t _).mp (ht.trans (inf_le_left.trans inf_le_left)))
      have hmt : t.move hu ≤ t := ⟨hu,le_rfl⟩
      obtain ⟨r,hr,hrU⟩ := hd _ ((condition_mono hmt).trans (ht.trans (inf_le_left.trans inf_le_right)))
      have hrq := (show r.base ≤ u from Pair.fst hr).trans huq
      have ex : ∃ r, Next i (fun j _ => f j) r := by
        refine ⟨r,hrq.trans hq,hrU,fun j hj => ⟨hrq.trans (hv ⟨j,hj⟩),?_⟩⟩
        rintro ⟨w,hwj,hwr⟩
        have hw : condition w ≤ C := (condition_mono hwj).trans
          (le_iSup_of_le (⟨f j,⟨⟨j,hj⟩,rfl⟩⟩ : Set.range v) le_rfl)
        exact positive w (bot_unique ((le_inf hw
          ((condition_mono (hwr.trans (hr.trans hmt))).trans (ht.trans inf_le_right))).trans
            inf_compl_eq_bot.le))
      have step : f i = select i (fun j _ => f j) := wellFounded_lt.fix_eq select i
      rw [step]
      simp only [select,dite_eq_left ex]
      exact Classical.choose_spec ex
  obtain ⟨i,j,hij,h⟩ := Pair.related f (fun i j h => ((inv j).2.2 i h).1)
  exact ((inv j).2.2 i hij).2 h
end IU.Model1636.Steps
