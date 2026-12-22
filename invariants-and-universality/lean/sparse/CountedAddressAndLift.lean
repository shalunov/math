module

public import PrintedSecondBank

@[expose] public section
open scoped Cardinal
universe u
namespace IU.ValencyUpper
open IU.Root
noncomputable section

variable {I : Type u} {κ θ : Cardinal.{u}} {b : I → Cardinal.{u}} (P : AddressPools b)

theorem mk_vertexName_le (c : I) (m : Cardinal.{u}) (hm : ℵ₀ ≤ m)
    (hb : b c ≤ m) (hI : Cardinal.mk I ≤ θ)
    (hD : Cardinal.mk (DegreeCode κ) ≤ m) (hp : m ^ θ = m)
    (hPast : ∀ a h, Cardinal.mk (P.Choice a c h) ≤ m) :
    Cardinal.mk (VertexName P κ c) ≤ m := by
  let I₀ := {a : I // b a < b c}
  let Past := ∀ a : I₀, P.Choice a.val c a.property
  let I₁ (d : DegreeCode κ) := {t : I // b c < b t ∧ b t ≤ d.value}
  let Future (d : DegreeCode κ) := I₁ d → (b c).ord.ToType
  let f (x : VertexName P κ c) : (b c).ord.ToType × (Σ d : DegreeCode κ, Past × Future d) :=
    (x.localIndex,⟨x.label,(fun a => x.past a.val a.property),
      (fun t => x.future t.val t.property.1 t.property.2)⟩)
  have hf : Function.Injective f := by
    intro x y h
    rcases x with ⟨xl,xd,xp,xf⟩
    rcases y with ⟨yl,yd,yp,yf⟩
    have hl : xl = yl := congrArg Prod.fst h
    have h₂ := congrArg Prod.snd h
    have hd : xd = yd := congrArg Sigma.fst h₂
    subst yl
    subst yd
    have hh := eq_of_heq (Sigma.mk.inj_iff.mp h₂).2
    have hP : xp = yp := by
      funext a ha
      exact congrFun (congrArg Prod.fst hh) ⟨a,ha⟩
    have hF : xf = yf := by
      funext a ha hd
      exact congrFun (congrArg Prod.snd hh) ⟨a,ha,hd⟩
    subst yp
    subst yf
    rfl
  have hP : Cardinal.mk Past ≤ m := mk_pi_le_fixed_power hm
    ((Cardinal.mk_subtype_le _).trans hI) (fun j => hPast j.val j.property) hp
  have hF (d : DegreeCode κ) : Cardinal.mk (Future d) ≤ m :=
    mk_pi_le_fixed_power hm ((Cardinal.mk_subtype_le _).trans hI)
      (fun _ => (Cardinal.mk_ord_toType (b c)).trans_le hb) hp
  have hD' : Cardinal.mk (Σ d : DegreeCode κ, Past × Future d) ≤ m := by
    rw [Cardinal.mk_sigma]
    apply ((Cardinal.sum_le_mk_mul_iSup _).trans (mul_le_mul' hD
      (ciSup_le' fun d => ?_))).trans_eq (Cardinal.mul_eq_self hm)
    rw [Cardinal.mk_prod,Cardinal.lift_id,Cardinal.lift_id]
    exact (mul_le_mul' hP (hF d)).trans_eq (Cardinal.mul_eq_self hm)
  refine (Cardinal.mk_le_of_injective hf).trans ?_
  rw [Cardinal.mk_prod,Cardinal.lift_id,Cardinal.lift_id,Cardinal.mk_ord_toType]
  exact (mul_le_mul' hb hD').trans_eq (Cardinal.mul_eq_self hm)

variable (α : Ordinal.{u}) (θ k : Cardinal.{u})

def printedAddressPools (hθ : ℵ₀ + α.card ≤ θ) (hθk : θ < k) :
    {P : AddressPools (entryScale (κ := ℵ_ α) (k := k)) // ∀ a c h,
      Cardinal.mk (P.Choice a c h) ≤ (entryScale c) ^ θ} := by
  have hω := (le_self_add : (ℵ₀ : Cardinal.{u}) ≤ ℵ₀ + α.card).trans hθ
  have hα := (le_add_self : α.card ≤ ℵ₀ + α.card).trans hθ
  refine addressPoolsOfSmallCovers entryScale (fun c => (entryScale c) ^ θ)
    (fun a => hω.trans (hθk.le.trans a.property.1)) (fun a c h => ?_)
  exact small_covers_of_aleph_index α θ (entryScale a) (entryScale c)
    hω hα (hθk.le.trans a.property.1) h.le c.val.value_lt _ (Cardinal.mk_ord_toType _)

theorem printedAddressPools_name_budget (hθ : ℵ₀ + α.card ≤ θ) (hθk : θ < k)
    (c : SuccessorEntry (ℵ_ α) k) :
    Cardinal.mk (VertexName (printedAddressPools α θ k hθ hθk).val (ℵ_ α) c) ≤ (entryScale c) ^ θ := by
  have hω := (le_self_add : (ℵ₀ : Cardinal.{u}) ≤ ℵ₀ + α.card).trans hθ
  have hb : θ ≤ entryScale c := hθk.le.trans c.property.1
  have hM : entryScale c ≤ (entryScale c) ^ θ :=
    Cardinal.self_le_power _ (Cardinal.one_le_aleph0.trans hω)
  exact mk_vertexName_le _ c _ (((hω.trans hb).trans hM)) hM
    (successorEntry_mk_le α θ k hθ) (((mk_degreeCode_aleph_le α).trans hθ).trans (hb.trans hM))
    (descriptionPower_fixed θ _ hω) ((printedAddressPools α θ k hθ hθk).property · c ·)

/-- Both actual banks for one fixed ordinary tuple, in the general
m_b<κ tail branch. The product budget pays for each bank once; no name-size
or profile-size hypothesis remains. -/
theorem fixed_ordinary_tuple_small_power_upper
    (p q : Cardinal.{u}) (hκ : (ℵ_ α).IsSingular)
    (hθ : ℵ₀ + α.card ≤ θ) (hθk : θ < k) (hk : k < ℵ_ α) (hkp : k = Order.succ p)
    (hSmall : ∀ j : SuccessorEntry (ℵ_ α) k, (entryScale j) ^ θ < ℵ_ α)
    (hBudget : IndependentMenuCover
      (fun j : SuccessorEntry (ℵ_ α) k => ((entryScale j) ^ θ).ord.ToType) entryScale q)
    (U : ∀ i : SuccessorEntry (ℵ_ α) k, SimpleGraph (entryScale i).ord.ToType) :
    ∃ E : CountedCappedFamily (ℵ_ α) (q * q),
      ∀ (V : Type u) (G : SimpleGraph V) (hV : Cardinal.mk V ≤ ℵ_ α)
        (_hd : ∀ x, valency G x < ℵ_ α)
        (_coord : ∀ i, G.induce (filteredLevel (graphEnumeration G (ℵ_ α) hV) (entryScale i)) ↪g U i),
        E.Covers G := by
  classical
  let P := (printedAddressPools α θ k hθ hθk).val
  have hb : IndependentMenuCover (VertexName P (ℵ_ α)) entryScale q :=
    independent_menu_cover_of_card_le (fun j => (printedAddressPools_name_budget α θ k hθ hθk j).trans_eq
      (Cardinal.mk_ord_toType ((entryScale j)^θ)).symm) hBudget
  obtain ⟨T,hT,hAll⟩ := hb
  have hEach (a : T) := second_bank_printed_small_powers α θ k P U a.val q hθ hθk hk hSmall hBudget
  let E (a : T) : CountedCappedFamily (ℵ_ α) q := (hEach a).choose
  have hCard : Cardinal.mk (Σ a : T, (E a).Index) ≤ q*q := by
    rw [Cardinal.mk_sigma]
    exact (Cardinal.sum_le_mk_mul_iSup _).trans (mul_le_mul' hT (ciSup_le' fun a => (E a).count))
  let J : CountedCappedFamily (ℵ_ α) (q*q) := {
    Index := Σ a : T, (E a).Index
    count := hCard
    Carrier := fun a => (E a.1).Carrier a.2
    graph := fun a => (E a.1).graph a.2
    size := fun a => (E a.1).size a.2
    degree := fun a => (E a.1).degree a.2 }
  refine ⟨J,fun V G hV hd coord => ?_⟩
  have hω := (le_self_add : (ℵ₀ : Cardinal.{u}) ≤ ℵ₀ + α.card).trans hθ
  let F := filtrationReadbackInput G (ℵ_ α) k p hκ hk (hω.trans hθk.le) hkp hV hd U coord
  obtain ⟨A,hA,hCov⟩ := hAll (F.requiredNames (P := P))
  let a : T := ⟨A,hA⟩
  obtain ⟨j,f,hf⟩ := (hEach a).choose_spec V G F hCov
  exact ⟨⟨a,j⟩,f,hf⟩

end
#print axioms printedAddressPools_name_budget
#print axioms fixed_ordinary_tuple_small_power_upper
end IU.ValencyUpper

