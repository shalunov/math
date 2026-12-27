import IUValuation
import IUCheckGround
import IUActualIndiscernibleRelativeHulls

/-! Restrict the actual preorder and its generic filter without changing
any condition, name or value. Rank bounds apply to arbitrary names. -/

noncomputable section
namespace IU.CardinalFoundation.Survival

open IUActualGroundForcing
universe u

variable {M Y : ZFSet.{u}} (P : InternalForcing M)
  (tr : Y.IsTransitive) (hc : P.carrier ∈ Y) (ho : P.orderCode ∈ Y)

abbrev restrict : InternalForcing Y where
  down := fun hy hx => tr.mem_trans hx hy
  carrier := P.carrier
  orderCode := P.orderCode
  carrier_mem := hc
  order_mem := ho
  order_sub := P.order_sub
  refl := P.refl
  trans := P.trans

theorem restrict_generic {G : Set P.Conditions} (sub : Y ⊆ M) (hg : Generic P G) :
    Generic (restrict P tr hc ho) G where
  nonempty := hg.nonempty
  directed := hg.directed
  upward := hg.upward
  meets := fun hd hs hdense => hg.meets (sub hd) hs hdense

theorem restrict_name (τ : ZFSet.{u}) :
    HereditaryName (restrict P tr hc ho) τ ↔ HereditaryName P τ := by
  induction τ using (InvImage.wf ZFSet.rank wellFounded_lt).induction with
  | h τ ih =>
    rw [hereditaryName_iff, hereditaryName_iff]
    constructor
    · rintro h e he
      obtain ⟨σ,p,rfl,hσ⟩ := h e he
      exact ⟨σ,p,rfl,(ih σ (child_rank he)).mp hσ⟩
    · rintro h e he
      obtain ⟨σ,p,rfl,hσ⟩ := h e he
      exact ⟨σ,p,rfl,(ih σ (child_rank he)).mpr hσ⟩

theorem restrict_val (G : Set P.Conditions) (τ : ZFSet.{u}) :
    val (restrict P tr hc ho) G τ = val P G τ := by
  induction τ using (InvImage.wf ZFSet.rank wellFounded_lt).induction with
  | h τ ih =>
    refine ZFSet.ext fun z => ?_
    rw [mem_val, mem_val]
    refine exists_congr fun σ => exists_congr fun p => and_congr_right fun he => ?_
    rw [ih σ (child_rank he)]

theorem restrict_check (x : ZFSet.{u}) :
    checkName (restrict P tr hc ho) x = checkName P x := by
  induction x using ZFSet.inductionOn with
  | _ x ih =>
    refine ZFSet.ext fun z => ?_
    rw [mem_checkName, mem_checkName]
    refine exists_congr fun y => and_congr_right fun hy => ?_
    rw [ih y hy]

theorem restrict_extension (G : Set P.Conditions) (sub : Y ⊆ M) :
    extension (restrict P tr hc ho) G ⊆ extension P G := by
  intro z hz
  obtain ⟨τ,hy,hτ,rfl⟩ := (mem_extension _ _ _).mp hz
  exact (mem_extension P G _).mpr
    ⟨τ,sub hy,(restrict_name P tr hc ho τ).mp hτ,restrict_val P tr hc ho G τ⟩

theorem restrict_mem_iff (G : Set P.Conditions) (z : ZFSet.{u}) :
    z ∈ extension (restrict P tr hc ho) G ↔
      ∃ τ ∈ Y, HereditaryName P τ ∧ z = val P G τ := by
  rw [mem_extension]
  simp only [restrict_name, restrict_val]

theorem rank_val_le (G : Set P.Conditions) (τ : ZFSet.{u}) :
    (val P G τ).rank ≤ τ.rank := by
  induction τ using (InvImage.wf ZFSet.rank wellFounded_lt).induction with
  | h τ ih =>
    refine ZFSet.rank_le_iff.mpr fun z hz => ?_
    obtain ⟨σ,p,he,_,rfl⟩ := (mem_val P G τ z).mp hz
    exact (ih σ (child_rank he)).trans_lt (child_rank he)

theorem rank_extension_le (G : Set P.Conditions) : (extension P G).rank ≤ M.rank := by
  refine ZFSet.rank_le_iff.mpr fun z hz => ?_
  obtain ⟨τ,hτ,_,rfl⟩ := (mem_extension P G z).mp hz
  exact (rank_val_le P G τ).trans_lt (ZFSet.rank_lt_of_mem hτ)

variable {G : Set P.Conditions}

theorem ground_subset (B : CheckFragment M) (hg : Generic P G) : M ⊆ extension P G :=
  fun x hx => (mem_extension P G x).mpr ⟨checkName P x,checkName_mem P B hx,
    hereditary_checkName P x,(val_checkName P G hg.nonempty x).symm⟩

theorem generic_mem (B : CheckFragment M) (hg : Generic P G) :
    filterSet P G ∈ extension P G :=
  (mem_extension P G _).mpr ⟨genericName P,genericName_mem P B,
    hereditary_genericName P,(val_genericName P G hg.nonempty).symm⟩

theorem rank_extension (B : CheckFragment M) (hg : Generic P G) :
    (extension P G).rank = M.rank :=
  le_antisymm (rank_extension_le P G) (ZFSet.rank_mono (ground_subset P B hg))

theorem ordinal_extension_iff (B : CheckFragment M) (hg : Generic P G)
    (cut : ∀ a : Ordinal.{u}, a.toZFSet ∈ M ↔ a < M.rank) (a : Ordinal.{u}) :
    a.toZFSet ∈ extension P G ↔ a.toZFSet ∈ M := by
  refine ⟨fun ha => (cut _).mpr ?_,fun ha => ground_subset P B hg ha⟩
  simpa only [Ordinal.rank_toZFSet, rank_extension P B hg] using ZFSet.rank_lt_of_mem ha

theorem ordinal_extension_level {level : ZFSet.{u} → Ordinal.{u} → ZFSet.{u}}
    (H : Relative.LevelObservation level) {A : ZFSet.{u}} {θ : Ordinal.{u}}
    (Q : InternalForcing (level A θ)) {F : Set Q.Conditions}
    (B : CheckFragment (level A θ)) (hf : Generic Q F) (a : Ordinal.{u}) :
    a.toZFSet ∈ extension Q F ↔ a < θ := by
  rw [ordinal_extension_iff Q B hf, H.toZFSet_mem_iff]
  intro b
  rw [H.toZFSet_mem_iff, H.rank_eq]

end IU.CardinalFoundation.Survival
