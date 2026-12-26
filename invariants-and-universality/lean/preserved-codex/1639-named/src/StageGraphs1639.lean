import OrdinaryRows1639
import StageHost1639
import IU1635Complete

/-! The actual locked preparation and separate preservation/reflection
of the group, law and embedding tests through the Cohen subalgebras. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
noncomputable section
open Cardinal IU.Root.Packing IU.Root.Ch17.JointGroups IU.Root.Ch17.JointGroups.Boundary
open EastonBV EastonBV.Name IU1631
namespace IU1639.NamedGroup
universe u
variable {κ : Cardinal.{u}}

def GCH : Prop := ∀ c : Cardinal.{u}, ℵ₀ ≤ c → (2 : Cardinal) ^ c = Order.succ c

theorem locked (g : GCH.{u}) : IU1635.LockedBlock (ℵ_ 2 : Cardinal.{u}) (ℵ_ 4) ℵ₁ := by
  have hh : (2 : Cardinal.{u}) ^ (ℵ_ 3) = ℵ_ 4 :=
    (g _ (second_regular.1.trans second_lt_third.le)).trans succ_three
  have hp : (ℵ_ 4 : Cardinal.{u}) ^ (ℵ_ 2) = ℵ_ 4 := by
    rw [← hh,← power_mul,Cardinal.mul_eq_left (second_regular.1.trans second_lt_third.le)
      second_lt_third.le (Cardinal.one_le_iff_ne_zero.mp (one_le_aleph0.trans second_regular.1))]
  exact IU1635.uni_locked_block_complete _ _ _
    ⟨g,isRegular_aleph_one,succ_one.symm,second_lt_fourth,hp⟩

/-- In an ordinary bounded-stage realization, the host is chosen before
every possible graph and still satisfies the original real code. -/
theorem one_host (hk : ℵ₀ ≤ κ) (h : HypothesisA κ) (R : ℕ → Prop)
    (hl : GroupLaw.{u} (equations R)) :
    ∃ H : Table κ Prop, modelTest R H ∧ ∀ A : Table κ Prop,
      modelTest R A → ∃ F, arrowTest A H F := by
  obtain ⟨Y,inst,hY,hE,hr⟩ := stage_host hk h _ hl
  let t := toOrdinalSlots hY
  refine ⟨guestCode t,(code_model R t).mpr hE,fun A hA => ?_⟩
  obtain ⟨G,g,s,rfl⟩ := realize A hA.1
  exact (realize_arrow s t).mpr (hr G ((mk_le_of_injective s.injective).trans_eq
    (mk_ord_toType κ)) ((code_model R s).mp hA))

theorem stage_order {i : Stage κ} (a b : AddStage i) :
    addStageMap i a ≤ addStageMap i b ↔ a ≤ b := by
  rw [← inf_eq_left,← map_inf,(addStageMap_injective i).eq_iff,inf_eq_left]

/-- Both input names and the map are arbitrary. In particular a new
embedding is allowed to depend on more coordinates than the two groups. -/
theorem eventual_graphs (hk : ℵ₀ ≤ κ) (p : AddFull κ) (R : ℕ → AddFull κ)
    (A H : Table κ (AddFull κ)) (F : Arrow κ (AddFull κ)) :
    ∃ i : Stage κ, ∀ j ≥ i, ∃ (q : AddStage j) (r : ℕ → AddStage j)
        (a b : Table κ (AddStage j)) (f : Arrow κ (AddStage j)),
      addStageMap j q = p ∧ addStageMap j ∘ r = R ∧
      push (addStageMap j) a = A ∧ push (addStageMap j) b = H ∧
      (∀ x y, addStageMap j (f x y) = F x y) ∧
      (q ≤ modelTest r a ↔ p ≤ modelTest R A) ∧
      (q ≤ groupTest b ↔ p ≤ groupTest H) ∧
      (q ≤ modelTest r b ↔ p ≤ modelTest R H) ∧
      (q ≤ arrowTest a b f ↔ p ≤ arrowTest A H F) := by
  have get := stage_codes (κ := κ) (B := AddFull κ) (S := AddStage (κ := κ))
    hk (add_ccc _) (addStageMap (κ := κ)) (addStage_mono κ) (addStage_dense hk)
  obtain ⟨i,hi⟩ := get R A.1 A.2
  obtain ⟨k,hk'⟩ := get (fun _ => p) H.1 H.2
  have hx : #(Slot κ) ≤ κ := (mk_ord_toType _).le
  obtain ⟨l,hl⟩ := stage_values (κ := κ) (B := AddFull κ) (S := AddStage (κ := κ))
    hk (add_ccc _) (addStageMap (κ := κ)) (addStage_mono κ) (addStage_dense hk)
      (slot_card_pair hk hx hx) (fun z => F z.1 z.2)
  refine ⟨max (max i k) l,fun j hj => ?_⟩
  obtain ⟨hjk,hjl⟩ := max_le_iff.mp hj
  obtain ⟨hji,hj'⟩ := max_le_iff.mp hjk
  obtain ⟨r,d,m,hr,hd,hm,_⟩ := hi j hji
  obtain ⟨w,e,n,hw,he,hn,_⟩ := hk' j hj'
  obtain ⟨g,hg⟩ := hl j hjl
  let q := w 0
  let a : Table κ (AddStage j) := (d,m)
  let b : Table κ (AddStage j) := (e,n)
  let f : Arrow κ (AddStage j) := fun x y => g (x,y)
  have hq : addStageMap j q = p := congrFun hw 0
  have ha : push (addStageMap j) a = A := Prod.ext hd hm
  have hb : push (addStageMap j) b = H := Prod.ext he hn
  have hf : (fun x y => addStageMap j (f x y)) = F :=
    funext fun x => funext fun y => congrFun hg (x,y)
  refine ⟨q,r,a,b,f,hq,hr,ha,hb,fun x y => congrFun (congrFun hf x) y,?_,?_,?_,?_⟩
  · rw [← stage_order q,map_model,hq,hr,ha]
  · rw [← stage_order q,map_group,hq,hb]
  · rw [← stage_order q,map_model,hq,hr,hb]
  · rw [← stage_order q,map_arrow,hq,hf,ha,hb]

end IU1639.NamedGroup
