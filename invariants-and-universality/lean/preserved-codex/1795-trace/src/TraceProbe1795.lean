import TraceBoundary1795

/-! A list of constant rules of length κ already detects both missing
powers. Use a single output bit at a fixed input to read off the subset. -/
noncomputable section
namespace IU1795
open Filter Cardinal IU1631 IU1794 IU1794.Extension IU1632 EastonBV EastonBV.Name
universe u
variable {B I : Type u} [CompleteBooleanAlgebra B] {M : Hull.{u}}
  {κ θ : Cardinal.{u}} {G : Generic M B}

def ConstantBank (G : Generic M B) (κ : Cardinal.{u}) (I : Type u) : Prop :=
  ∀ a : Trace M (Color κ) → RealSet M, ∃ L : Name B, Own M L ∧
    ∀ z : Trace M (Color κ), Decoder G I κ (Raw.read L (key z.val)) ∧
      ∀ t : I → Trace M (Color κ), evaluate G (Raw.read L (key z.val)) t = a z

theorem constantCut (κ : Cardinal.{u}) :
    ∀ᶠ M in club, ∃ j : Trace M (Color (2 ^ κ)), j.val.toOrd.val = κ.ord := by
  let j : Color (2 ^ κ) := Ordinal.ToType.mk ⟨κ.ord,ord_lt_ord.mpr (cantor κ)⟩
  exact (has j).mono fun _ h => ⟨⟨j,h⟩,congrArg Subtype.val (Ordinal.ToType.mk.symm_apply_apply _)⟩

theorem BankGraphs.constants (hb : BankGraphs G κ I)
    (cut : ∃ j : Trace M (Color (2 ^ κ)), j.val.toOrd.val = κ.ord) :
    ConstantBank G κ I := by
  obtain ⟨j,hj⟩ := cut
  have h := hb j
  rw [hj] at h
  intro a
  obtain ⟨L,hl,_,hd,he⟩ := h (fun i _ => a i)
  refine ⟨L,hl,fun z => ⟨hd _ z.property,fun t => ?_⟩⟩
  have e := congrFun (he z) ((labelEquiv M κ).symm ∘ t)
  simpa only [decode,Function.comp_def,Equiv.apply_symm_apply] using e.symm

def probe (I : Type u) (c : Color κ) (n : N.{u}) (L : Name B) (z : Color κ) : B :=
  ⨆ y : Name B, mem y (Cantor B) ⊓
    atTuple (Raw.read L (key z)) (fun _ : I => checked B c) y ⊓ mem (checked B n) y

theorem probeTruth (I : Type u) (c : Color κ) (n : N.{u}) (L : Name B) (z : Color κ) :
    Truth (probe I c n L z) (fun M G =>
      ∃ y : Name B, Own M y ∧ (In G y (Cantor B) ∧
        Decodes G (Raw.read L (key z)) (fun _ : I => checked B c) y) ∧
        In G (checked B n) y) :=
  Truth.some fun y => ((Truth.atom (mem y (Cantor B))).and
    (Truth.atom (atTuple (Raw.read L (key z)) (fun _ : I => checked B c) y))).and
    (Truth.atom (mem (checked B n) y))

theorem probeReads [Fintype I] (c : Color κ) (n : N.{u}) :
    ∀ᶠ M in club, ∀ G : Generic M B, Sound G I κ →
      ∀ L : Name B, Own M L →
        Own M (Power.bits (probe I c n L)) ∧
        ∀ hc : Has M c, ∀ hn : Has M n, ∀ z : Trace M (Color κ),
          Decoder G I κ (Raw.read L (key z.val)) →
          (z ∈ support G κ (Power.bits (probe I c n L)) ↔
           (⟨n,hn⟩ : Trace M N) ∈ evaluate G (Raw.read L (key z.val))
              (fun _ : I => (⟨c,hc⟩ : Trace M (Color κ)))) := by
  have t : ∀ᶠ M in club, ∀ L : Name B, Own M L → ∀ z : Color κ, Has M z →
      ∀ G : Generic M B, G.holds (probe I c n L z) ↔
        ∃ y : Name B, Own M y ∧ (In G y (Cantor B) ∧
          Decodes G (Raw.read L (key z)) (fun _ : I => checked B c) y) ∧
          In G (checked B n) y :=
    diagonal fun L => diagonalS fun z => probeTruth I c n L z
  filter_upwards [t,diagonal (fun L : Name B => own (Power.bits (probe I c n L)))]
    with M ht ho G sound L hl
  refine ⟨ho L hl,fun hc hn z d => ?_⟩
  let u : I → Trace M (Color κ) := fun _ => ⟨c,hc⟩
  change G.holds (mem (checked B z.val) (Power.bits _)) ↔ _
  rw [Power.mem_bits,ht L hl _ z.property G]
  constructor
  · rintro ⟨y,hy,⟨hr,dec⟩,hbit⟩
    have e := (eval_iff sound d u _ (fun _ => reflexive _ _) hy hr).mpr dec
    rw [show evaluate G (Raw.read L (key z.val)) (fun _ : I => (⟨c,hc⟩ : Trace M (Color κ))) =
      bits G y from e]
    exact hbit
  · intro h
    obtain ⟨y,⟨hy,hr,dec⟩,e⟩ := total sound d u
    change (⟨n,hn⟩ : Trace M N) ∈ evaluate G (Raw.read L (key z.val)) u at h
    rw [e] at h
    exact ⟨y,hy,⟨hr,dec⟩,h⟩

/-- Prove fullness, including the external κ power, using only
representability of constant-valued rules in a single array. -/
theorem powersFromConstants (I : Type u) [Fintype I] (hk : ℵ₀ ≤ κ) :
    ∀ᶠ M in club, ∀ G : Generic M B, ConstantBank G κ I →
      CompletePower G ℵ₀ ∧ CompletePower G κ := by
  classical
  let c := zeroColor hk
  let n := zeroColor (κ := ℵ₀) (le_refl (ℵ₀ : Cardinal.{u}))
  filter_upwards [has c,has n,sound (B := B) (I := I) κ,probeReads (B := B) (I := I) c n]
    with M hc hn hs hp G h
  let z : Trace M (Color κ) := ⟨c,hc⟩
  constructor
  · intro a
    obtain ⟨L,_,f⟩ := h (fun _ => a)
    obtain ⟨y,⟨hy,hr,_⟩,e⟩ := total (hs G) (f z).1 (fun _ => z)
    exact ⟨⟨_,y,hy,hr,rfl⟩,e.symm.trans ((f z).2 _)⟩
  · intro S
    let a : Trace M (Color κ) → RealSet M := fun i => fun _ => i ∈ S
    obtain ⟨L,hl,f⟩ := h a
    obtain ⟨ho,read⟩ := hp G (hs G) L hl
    have hi : In G (Power.bits (probe I c n L)) (Power.name B κ) := by
      unfold In
      rw [Power.mem_name,Power.bits_sub]
      exact G.top
    refine ⟨⟨_,_,ho,hi,rfl⟩,Set.ext fun i => ?_⟩
    change i ∈ support G κ (Power.bits (probe I c n L)) ↔ _
    rw [read hc hn i (f i).1,(f i).2]
    rfl

theorem powersFromBanks (I : Type u) [Fintype I] (hk : ℵ₀ ≤ κ) :
    ∀ᶠ M in club, ∀ G : Generic M B, BankGraphs G κ I →
      CompletePower G ℵ₀ ∧ CompletePower G κ := by
  filter_upwards [powersFromConstants (B := B) I hk,constantCut κ] with _ f h G b
  exact f G (b.constants h)

/-- The missing constant arrays need not use any unrepresented real.
Already a two-valued array with fixed represented outputs can fail. -/
theorem missingBinaryBank (I : Type u) [Fintype I] (hk : ℵ₀ ≤ κ) :
    ∀ᶠ M in club, M.Countable → ∀ G : Generic M B, Slice G κ θ →
      ∃ a : Trace M (Color κ) → RealSet M,
        (∀ i, a i = ∅ ∨ a i = Set.univ) ∧
        (∀ i, ∃ r : ImagePower G ℵ₀, r.val = a i) ∧
        ¬ ∃ L : Name B, Own M L ∧
          ∀ z : Trace M (Color κ), Decoder G I κ (Raw.read L (key z.val)) ∧
            ∀ t : I → Trace M (Color κ), evaluate G (Raw.read L (key z.val)) t = a z := by
  classical
  let c := zeroColor hk
  let n := zeroColor (κ := ℵ₀) (le_refl (ℵ₀ : Cardinal.{u}))
  let empty : Color (ℵ₀ : Cardinal.{u}) → B := fun _ => ⊥
  let full : Color (ℵ₀ : Cardinal.{u}) → B := fun _ => ⊤
  filter_upwards [has c,has n,sound (B := B) (I := I) κ,probeReads (B := B) (I := I) c n,
    own (Power.bits empty),own (Power.bits full)] with M hc hn hs hp he hu hm G s
  have no := (s.obstruction hm).2.2.1
  unfold CompletePower Function.Surjective at no
  push Not at no
  obtain ⟨S,hS⟩ := no
  let a : Trace M (Color κ) → RealSet M := fun i => fun _ => i ∈ S
  have binary (i) : a i = ∅ ∨ a i = Set.univ := by
    by_cases h : i ∈ S
    · exact Or.inr (Set.ext fun _ => iff_of_true h trivial)
    · exact Or.inl (Set.ext fun _ => iff_of_false h (Set.notMem_empty _))
  have real (b : Color (ℵ₀ : Cardinal.{u}) → B) : In G (Power.bits b) (Cantor B) := by
    change G.holds (mem _ (Power.name B ℵ₀))
    rw [Power.mem_name,Power.bits_sub]
    exact G.top
  refine ⟨a,binary,fun i => ?_,?_⟩
  · rcases binary i with e|e
    · refine ⟨⟨_,_,he,real empty,rfl⟩,?_⟩
      rw [e]
      apply Set.eq_empty_of_forall_notMem
      intro j
      change ¬ G.holds (mem _ (Power.bits empty))
      rw [Power.mem_bits]
      exact G.bot
    · refine ⟨⟨_,_,hu,real full,rfl⟩,?_⟩
      rw [e]
      apply Set.eq_univ_of_forall
      intro j
      change G.holds (mem _ (Power.bits full))
      rw [Power.mem_bits]
      exact G.top
  · rintro ⟨L,hl,f⟩
    obtain ⟨ho,read⟩ := hp G (hs G) L hl
    have hi : In G (Power.bits (probe I c n L)) (Power.name B κ) := by
      unfold In
      rw [Power.mem_name,Power.bits_sub]
      exact G.top
    apply hS ⟨_,_,ho,hi,rfl⟩
    apply Set.ext
    intro i
    change i ∈ support G κ (Power.bits (probe I c n L)) ↔ _
    rw [read hc hn i (f i).1,(f i).2]
    rfl

end IU1795
