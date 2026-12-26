import IU1635Basic
import IU1637Omitted
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
noncomputable section
universe u
namespace IU1635
open Cardinal Order Set Ordinal EastonGround EastonBV EastonBV.Name LockedRows
open DeltaCount (Stage)
variable {Λ θ ν : Cardinal.{u}}

variable {P X : Type u} [Preorder P]
local notation "B" => PosetRO P
abbrev CC (P : Type u) [Preorder P] (Λ : Cardinal.{u}) :=
  DeltaCount.ChainCondition (succ Λ) (@SparseNames.Compatible P _)

theorem no_bottom (p : P) : ¬ condition p ≤ ⊥ :=
  fun h => IU1637.condition_nonzero p (bot_unique h)

theorem signed_bank (cc : CC P Λ) (d : B) :
    ∃ s : Set P, #s ≤ Λ ∧
      (∀ u ∈ s, condition u ≤ d ∨ condition u ≤ dᶜ) ∧
      ∀ p, ∃ q ≤ p, ∃ u ∈ s, q ≤ u := by
  obtain ⟨s,hs,ha,hp⟩ := SparseNames.exists_deciding_antichain _ (IU1637.decide_below d)
  refine ⟨s,lt_succ_iff.mp (cc s (fun _ hx _ hy h => ha hx hy h)),hs,?_⟩
  intro p
  obtain ⟨u,hu,q,hq,hqu⟩ := hp p
  exact ⟨q,hq,u,hu,hqu⟩

theorem ro_size (h : Hyp Λ θ ν) (hs : #P ≤ θ) (cc : CC P Λ) :
    #B ≤ θ := by
  choose s hsz hd hp using signed_bank cc
  let f (d : B) : {s : Set P // #s ≤ Λ} :=
    ⟨{u ∈ s d | condition u ≤ d}, (mk_le_mk_of_subset (sep_subset _ _)).trans (hsz d)⟩
  have mono (d e : B) (he : f d = f e) : d ≤ e := by
    apply le_of_positive_dense
    intro p hpd
    obtain ⟨q,hq,u,hu,hqu⟩ := hp d p
    rcases hd d u hu with h' | h'
    · have hm : u ∈ (f e).val := he ▸ (show u ∈ (f d).val from ⟨hu,h'⟩)
      exact ⟨q,hq,(condition_le_iff _ _).1 ((condition_mono hqu).trans hm.2)⟩
    · have hc := (condition_mono hq).trans ((condition_le_iff _ _).2 hpd)
      exact (no_bottom q ((le_inf hc ((condition_mono hqu).trans h')).trans_eq inf_compl_eq_bot)).elim
  exact (mk_le_of_injective (f := f) (fun d e he => (mono d e he).antisymm (mono e d he.symm))).trans
    (h.smallSets hs)

theorem list_of_bound [Nonempty X] (h : #X ≤ θ) :
    ∃ f : Stage θ → X, Function.Surjective f := by
  obtain ⟨e⟩ := (Cardinal.le_def _ _).1 (h.trans_eq (mk_ord_toType θ).symm)
  exact ⟨_,Function.invFun_surjective e.injective⟩

theorem arrow_bound (h : Hyp Λ θ ν) {Y : Type u} (hx : #X ≤ Λ) (hy : #Y ≤ θ) :
    #(X → Y) ≤ θ := by
  rw [mk_arrow,Cardinal.lift_id,Cardinal.lift_id]
  exact (power_le_power_right hy).trans ((power_le_power_left (aleph0_pos.trans_le h.big).ne' hx).trans h.power.le)

theorem power_upper (h : Hyp Λ θ ν) (hs : #P ≤ θ) (cc : CC P Λ) {κ : Cardinal.{u}} (hk : κ ≤ Λ) :
    ∃ f : Stage θ → Stage κ → B, ∀ g : Stage κ → B, (⨆ i, sameBits P g (f i)) = ⊤ := by
  obtain ⟨f,hf⟩ := list_of_bound (arrow_bound h ((mk_ord_toType κ).trans_le hk) (ro_size h hs cc))
  refine ⟨f,fun g => top_unique ?_⟩
  obtain ⟨i,rfl⟩ := hf g
  exact le_iSup_of_le i (le_iInf fun _ => le_inf
    (le_himp_iff.2 inf_le_right) (le_himp_iff.2 inf_le_right))

def fixedLabel (P : Type u) [Preorder P] (x : Stage Λ) : Label P Λ := by
  classical
  refine ⟨fun y => if y = x then ⊤ else ⊥,top_unique (le_iSup_of_le x (by simp)),?_⟩
  intro i j h
  by_cases e : i = x
  · subst i
    simp [Ne.symm h]
  · simp [e]

theorem tables_upper (h : Hyp Λ θ ν) (hs : #P ≤ θ) (cc : CC P Λ) :
    ∃ H : Stage θ → Name B, ∀ G : Stage Λ → Stage ν → B,
      (⨆ i, ⨆ r, ⨆ t, represents P Λ ν G (H i) r t) = ⊤ := by
  classical
  have hv := (mk_ord_toType Λ).le
  obtain ⟨e⟩ := (Cardinal.le_def _ _).1 (((mk_ord_toType ν).trans_le h.nu.le).trans_eq (mk_ord_toType Λ).symm)
  obtain ⟨f,hf⟩ := list_of_bound (arrow_bound h hv (arrow_bound h hv (ro_size h hs cc)))
  refine ⟨fun i => graphMatrix (ordLabel Λ.ord) (f i),fun G => top_unique ?_⟩
  let : Nonempty (Stage ν) := stage_nonempty_of_regular h.reg
  obtain ⟨i,hi⟩ := hf (fun x y => G x (Function.invFun e y))
  refine le_iSup_of_le i (le_iSup_of_le (fixedLabel P) (le_iSup_of_le
    (fun y => fixedLabel P (e y)) ?_))
  refine le_iInf fun x => le_iInf fun y => le_iInf fun a => le_iInf fun b => ?_
  unfold checkedGraphRead
  rw [ground_graphMatrix_read _ (ordLabel_inj _),hi]
  by_cases ha : a = x
  · subst a
    by_cases hb : b = e y
    · subst b
      dsimp only
      rw [Function.leftInverse_invFun e.injective y]
      exact le_himp_iff.2 (le_inf (le_himp_iff.2 inf_le_right) (le_himp_iff.2 inf_le_right))
    · simp [fixedLabel,hb]
  · simp [fixedLabel,ha]

end IU1635
