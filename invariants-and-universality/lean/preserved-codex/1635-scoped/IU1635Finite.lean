import IU1635Prefix
/-! For ν > ω use the public named D¹ pair theorem directly. For
ν = ω the following argument avoids stationary colour assumptions.
Decide the whole finite ticket along a descending sequence of top rows,
then restrict each colour to the eventual root. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
noncomputable section
universe u
namespace IU1635
open Cardinal Order Set Ordinal EastonGround EastonBV EastonBV.Name LockedRows
open DeltaCount (Stage)
variable {Λ θ ν : Cardinal.{u}}
open ShelahActual
local notation "V" => Stage (succ ν)
local notation "T" => Stage θ
local notation "P" => Prep θ ν
local notation "B" => PosetRO P
local notation "Atom" => ExactAtom V
namespace Gates
variable {g : Gates θ ν}

local notation "L" => (ordLabel (Cardinal.ord (succ ν)))
local notation "X" => T ⊕ (V ⊕ V)

theorem history {J : Type u} (h : ν.IsRegular) (p : P) (D : V → P → J → Prop)
    (hd : ∀ i r, ∃ q ≤ r, ∃ a, D i q a) :
    ∃ f : V → P, Antitone (fun i => (f i).val.1) ∧
      ∀ i, f i ≤ p ∧ ∃ a, D i (f i) a := by
  classical
  let Req (i : V) (past : ∀ j : V, j < i → P) (q : P) :=
    (q ≤ p ∧ ∃ a, D i q a) ∧ ∀ j (hj : j < i), q.val.1 ≤ (past j hj).val.1
  let step (i : V) (past : ∀ j : V, j < i → P) :=
    if e : ∃ q, Req i past q then e.choose else p
  let f : V → P := wellFounded_lt.fix step
  have good (i : V) : Req i (fun j _ => f j) (f i) := by
    induction i using (wellFounded_lt (α := V)).induction with
    | h i ih =>
      suffices he : ∃ q, Req i (fun j _ => f j) q by
        rw [show f i = step i (fun j _ => f j) from WellFounded.fix_eq _ _ _]
        dsimp only [step]
        rw [dite_eq_left he]
        exact he.choose_spec
      let t (j : Iio i) := (f j.val).val.1
      have ht : Antitone t := by
        intro j k hj
        exact hj.lt_or_eq.elim (fun e => (ih k.val k.property).2 j.val e) (fun e => e ▸ le_rfl)
      obtain ⟨u,hu,hu'⟩ := lowerBound_below_wellOrder (row_closedBelow (isRegular_succ h.aleph0_le))
        (DeltaCount.stage_initial_small i) t ht (base := p.val.1)
        (fun j => (ih j.val j.property).1.1.1)
      obtain ⟨q,hq,a,ha⟩ := hd i (putTop p u hu)
      exact ⟨q,⟨hq.trans (putTop_le _ _ _),a,ha⟩,fun j hj => hq.1.trans (hu' ⟨j,hj⟩)⟩
  exact ⟨f,fun i j hij => hij.lt_or_eq.elim (fun e => (good j).2 i e) (fun e => e ▸ le_rfl),
    fun i => (good i).1⟩

theorem subsequence (h : Hyp (succ ν) θ ν) (f : V → P) (hf : Antitone (fun i => (f i).val.1))
    (e : V ↪ V) : ∃ i j, e i < e j ∧ SparseNames.Compatible (f (e i)) (f (e j)) := by
  let t (i : V) := (f i).val.1
  let W (a : T) := ⋃ j, (t j).value a
  have ht : DirectedBelow t := fun i j => ⟨max i j,hf (le_max_left _ _),hf (le_max_right _ _)⟩
  have hw (a b : T) (ne : a ≠ b) : #(W a ∩ W b : Set V) ≤ ν :=
    lt_succ_iff.mp (union_inter_size_without_occupancy ht a b ne (aleph0_pos.trans_le h.omega))
  let u (i : V) : Thinning W ν := ⟨(f (e i)).val.2,fun a => ((f (e i)).property a).trans
    (subset_iUnion (fun j => (t j).value a) (e i))⟩
  obtain ⟨i,j,ne,r,hi,hj⟩ := thinning_chain_condition h.reg h.sm hw u
  have hreg := h.reg.aleph0_le
  rcases (e.injective.ne ne).lt_or_gt with h|h
  · obtain ⟨q,hq,hq'⟩ := coherent_common_below (A := T) (ν := ν) (by exact hreg) (f (e j))
      (f (e i)) (hf h.le) ⟨r.val,hj,hi⟩
    exact ⟨i,j,h,q,hq',hq⟩
  · exact ⟨j,i,h,SparseNames.compatible_comm.mp
      (coherent_common_below hreg (f (e i)) (f (e j)) (hf h.le) ⟨r.val,hi,hj⟩)⟩


def restrictField {U W : Set X} (e : U ⊆ W) : RootField U → RootField W
  | .inl (i,x) => .inl (⟨i.val,e i.property⟩,⟨x.val,e x.property⟩)
  | .inr (.inl (i,x)) => .inr (.inl (⟨i.val,e i.property⟩,⟨x.val,e x.property⟩))
  | .inr (.inr (.inl (i,x))) => .inr (.inr (.inl (⟨i.val,e i.property⟩,⟨x.val,e x.property⟩)))
  | .inr (.inr (.inr (i,x))) => .inr (.inr (.inr (⟨i.val,e i.property⟩,⟨x.val,e x.property⟩)))

theorem restrictRead {J : Type u} {H : T → Name B} (M : ∀ i, V → ActualStation (H i))
    (D : DTwoFields T J ν) (h : ν.IsRegular) {U W : Set X} (e : U ⊆ W) (a : J) (k : RootColour W) :
    actualRootRead h M D W a k ≤ actualRootRead h M D U a (k ∘ restrictField e) := by
  apply le_iInf
  rintro (⟨i,x⟩|⟨i,x⟩|⟨i,x⟩|⟨i,x⟩)
  · exact iInf_le (fun b => rootFieldRead h M D a W b (k b)) (restrictField e (.inl (i,x)))
  · exact iInf_le (fun b => rootFieldRead h M D a W b (k b)) (restrictField e (.inr (.inl (i,x))))
  · exact iInf_le (fun b => rootFieldRead h M D a W b (k b)) (restrictField e (.inr (.inr (.inl (i,x)))))
  · exact iInf_le (fun b => rootFieldRead h M D a W b (k b)) (restrictField e (.inr (.inr (.inr (i,x)))))

set_option maxHeartbeats 800000 in
theorem namedPair {J : Type u} {H : T → Name B} (M : ∀ i, V → ActualStation (H i))
    (D : DTwoFields T J ν) (h : Hyp (succ ν) θ ν) (A : V → J → B) (ht : ∀ i, (⨆ a, A i a) = ⊤)
    (hu : ∀ i a b, a ≠ b → Disjoint (A i a) (A i b))
    (hl : ∀ i a t x z, (x,z) ∈ D.moves a t → A i a ≤ printedAllowedValue (M t) x (check (L z)))
    (p : P) : ∃ q ≤ p, ∃ i j : V, i < j ∧ ∃ a b, RawCrossValid D a b ∧
      condition q ≤ A i a ⊓ A j b := by
  classical
  have hr := isRegular_succ h.reg.aleph0_le
  by_cases ho : ℵ₀ < ν
  · let t : T := Ordinal.ToType.mk ⟨0,Cardinal.ord_pos.mpr (aleph0_pos.trans_le h.big)⟩
    exact coherent_actual_named_DOne_pair h.reg ho (fun b hb _ => h.gch b hb) M D A ht hu hl
      t (Classical.choice (stage_nonempty_of_regular hr)) p
  let R (i : V) (q : P) (a : J) := condition q ≤ A i a ∧
    ∃ k, condition q ≤ actualRootRead h.reg M D (D.ticket a) a k
  have hd (i : V) (r : P) : ∃ q ≤ r, ∃ a, R i q a := by
    obtain ⟨u,hu,a,ha⟩ := condition_choose (show condition r ≤ ⨆ a, A i a by rw [ht]; exact le_top)
    obtain ⟨q,hq,k,hk⟩ := condition_choose (ha.trans
      (actualRootRead_covers h.reg M D a _ (D.small a) (A i a) (hl i a)))
    exact ⟨q,hq.trans hu,a,(condition_mono hq).trans ha,k,hk⟩
  obtain ⟨f,hf,hf'⟩ := history h.reg p R hd
  choose a ha k hk using fun i => (hf' i).2
  let U (i : V) := D.ticket (a i)
  obtain ⟨I,hI,W,hW⟩ := DeltaCount.delta_general h.reg h.sm U (fun i => D.small (a i))
  have : Nontrivial I := one_lt_iff_nontrivial.mp ((one_lt_aleph0.trans_le h.omega).trans_eq hI.symm)
  have sub (i : I) : W ⊆ D.ticket (a i.val) := by
    obtain ⟨j,hj⟩ := exists_ne i
    exact DeltaCount.root_subset hW i.property j.property (fun e => hj (Subtype.ext e.symm))
  let j₀ := Classical.choice (inferInstance : Nonempty I)
  have hw : #W < ν := (mk_le_mk_of_subset (sub j₀)).trans_lt (D.small _)
  let c (i : I) : RootColour W := k i.val ∘ restrictField (sub i)
  obtain ⟨l,hl⟩ := DeltaCount.full_size_fiber hr hI.ge ((rootColour_card h.reg h.sm hw).trans_lt h.nu) c
  obtain ⟨e⟩ := (Cardinal.le_def _ _).mp ((mk_ord_toType _).trans_le hl)
  let b : V ↪ V := ⟨fun i => (e i).val.val, fun _ _ hij => e.injective (Subtype.ext (Subtype.ext hij))⟩
  obtain ⟨i,j,hij,q,hi,hj⟩ := subsequence h f hf b
  have read (x : V) : condition (f (b x)) ≤ actualRootRead h.reg M D W (a (b x)) l := by
    rw [← (e x).property]
    exact (hk _).trans (restrictRead M D h.reg (sub (e x).val) _ _)
  exact ⟨q,hi.trans (hf' _).1,b i,b j,hij,a _,a _,actualRootRead_sound h.reg M D _ _ W q l
    (hW _ (e i).val.property _ (e j).val.property hij.ne)
    (le_inf ((condition_mono hi).trans (read i)) ((condition_mono hj).trans (read j))),
    le_inf ((condition_mono hi).trans (ha _)) ((condition_mono hj).trans (ha _))⟩

end Gates
end IU1635
