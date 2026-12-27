import SignedUpper1639

/-! Simultaneous reading of a countable probe map. A fresh bit can be
changed after the row image has been chosen. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
noncomputable section
open Cardinal IU.Root.Packing IU.Root.Ch17.JointGroups IU.Root.Ch17.JointGroups.Boundary
open scoped commutatorElement
open EastonBV EastonBV.Name IU1632 EastonGround IU.Model1636
namespace IU1639.NamedGroup.Successive
open Middle
variable {P Q : Type} [Preorder P] [Preorder Q] {X Y : Type}

open IU1637Cohen

theorem basic_below {b : PosetRO P} (hb : ⊥ < b) : ∃ p, condition p ≤ b := by
  by_contra hn
  exact hb.not_ge fun p hp => (hn ⟨p,(condition_le_iff _ _).mpr hp⟩).elim

theorem freeze_sequence [Nonempty X] (cl : SparseSpectrum.ClosedBelow ℵ₁ P) (cc : Ccc Q)
    (t : ℕ → Index (PosetRO (P × Q)) X) (p : P) :
    ∃ a ≤ p, ∃ u : ℕ → Index (PosetRO Q) X, ∀ n x,
      fstB P Q (condition a) ⊓ sndB P Q ((u n).piece x) ≤ (t n).piece x := by
  have ht : (⊤ : PosetRO Q) ≤ ⨆ _ : X, (⊤ : PosetRO Q) := le_iSup (fun _ : X => (⊤ : PosetRO Q)) (Classical.arbitrary X)
  let : Nonempty (Index (PosetRO Q) X) := ⟨(Index.select _ ht).choose⟩
  choose s hs using fun n => encode cl cc id Function.surjective_id (t n)
  obtain ⟨f,hf⟩ := short_choice cl s
  obtain ⟨a,ha,u,hu⟩ := condition_choose (show condition p ≤ ⨆ i, f.piece i from
    le_top.trans f.total.ge)
  refine ⟨a,ha,u,fun n x => ?_⟩
  have he := OrderHomClass.mono (fstB P Q) (hu.trans (hf u n))
  exact (inf_le_inf_right _ he).trans (reverse_index (t := t n)
    (u := imageIndex (sndB P Q) (u n)) (hs n (u n)) x)

theorem clear_column (u : ℕ → Index (PosetRO Columns) Tag) :
    ∃ S : Set (Stage K), #S ≤ ℵ₀ ∧ ∀ y ∉ S, ∀ (q : Columns) n,
      (y,n) ∉ dom q → ∀ k : ℕ, ∃ r ≤ q, (y,n) ∉ dom r ∧ ∃ j, condition r ≤ (u k).piece j := by
  have cc : Ccc Columns := chainCondition isRegular_aleph0 (powerlt_aleph0 le_rfl).le
  obtain ⟨S,hs,h⟩ := IU1637.partition_support le_rfl cc Prod.fst le_rfl mk_nat.le
    (fun k => (u k).piece) (fun k => (u k).total) (fun k _ _ e => (u k).apart e)
  refine ⟨S,hs,fun y hy q n hn k => ?_⟩
  obtain ⟨r,hr,j,hj⟩ := condition_choose (show condition q ≤ ⨆ j, (u k).piece j from
    le_top.trans (u k).total.ge)
  let T : Set (Stage K × Slot ℵ₀) := Prod.fst ⁻¹' S
  have he : ∀ {x b c}, (x,b) ∈ q.graph → (x,c) ∈ (restrict T r).graph → b=c :=
    fun hb hc => r.functional (IU1637Cohen.le_def.mp hr hb) hc.1
  let w := IU1637Cohen.merge le_rfl q (restrict T r) he
  have hw : w ≤ restrict T r := Set.subset_union_right
  refine ⟨w,Set.subset_union_left,?_,j,(condition_mono hw).trans (h k j r hj)⟩
  intro hmem
  obtain ⟨b,hb|hb⟩ := mem_dom.mp hmem
  · exact hn (mem_dom.mpr ⟨b,hb⟩)
  exact hy hb.2

def probe (P : Type) [Preorder P] (y : Stage K) (n : Slot ℵ₀) : All P :=
  sndB P Columns (IU1637Cohen.bit ℵ₀ (y,n))

theorem flip_probe {i : Stage K} {y : Stage K} (hy : i ≤ y)
    (a : Cut P i) (p : P) (q : Columns) (n : Slot ℵ₀) (hn : (y,n) ∉ dom q)
    (ht : condition (p,q) ⊓ probe P y n ≤ cutHom P i a)
    (hf : condition (p,q) ⊓ (probe P y n)ᶜ ≤ (cutHom P i a)ᶜ) : False := by
  let q' (b) := put le_rfl q (y,n) hn b
  have hm (b) : condition (p,q' b) ≤ condition (p,q) :=
    condition_mono ⟨le_rfl,put_le le_rfl q _ hn b⟩
  have hp : condition (p,q' true) ≤ probe P y n :=
    ((right P Columns).hit _ _).mpr (bit_true (put_bit le_rfl q _ hn _))
  have hq : condition (p,q' false) ≤ (probe P y n)ᶜ := by
    unfold probe
    rw [← map_compl']
    exact ((right P Columns).hit _ _).mpr (bit_false (put_bit le_rfl q _ hn _))
  have act (b) : (restrictMap P i).f (p,q' b) = (p,project (initialCoords i) q) :=
    Prod.ext rfl (project_put le_rfl q _ hn (show (y,n) ∉ initialCoords i from not_lt.mpr hy) b)
  have h₁ := ((restrictMap P i).hit _ _).mp ((le_inf (hm true) hp).trans ht)
  have hc : condition (p,q' false) ≤ cutHom P i a := by
    apply ((restrictMap P i).hit _ _).mpr
    rwa [act true,← act false] at h₁
  exact IU1635.no_bottom _ ((le_inf hc ((le_inf (hm false) hq).trans hf)).trans_eq inf_compl_eq_bot)

end IU1639.NamedGroup.Successive
