import ReadArrow1639
import RepresentLaws1639

/-! Internal and unrestricted graph lists both face the same binary
obstruction. The guest is a new domain and a new multiplication graph
constructed from every Boolean matrix. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
noncomputable section
open Cardinal IU.Root.Packing IU.Root.Ch17.JointGroups.Boundary IU1631 IU1632 IU1638
namespace IU1639.NamedGroup
universe u
variable {κ : Cardinal.{u}} {B S : Type u} [CompleteBooleanAlgebra B] [Group S]
    {p s : B} {H : Table κ B} {F : Arrow κ B}

def decoder (H : Table κ B) : Named B 2 κ Bitslot.{u} :=
  fun t => binaryName (central H (t 0) (t 1))ᶜ

theorem reads (hk : ℵ₀ ≤ κ) (U : Roster κ B S)
    (A : Named B 2 κ Bitslot.{u}) (r c : Slot κ → S)
    (hb : ∀ v : Fin 2 → Slot κ,
      let d := U.D.eq (r (v 0) * c (v 1)) (c (v 1) * r (v 0))
      (A v).piece no ≤ d ∧ p ⊓ (A v).piece yes ⊓ d = ⊥)
    (hs : s ≤ p) (hh : p ≤ groupTest H) (hf : s ≤ arrowTest U.A H F) :
    ∃ l : Labels B 2 κ κ, Reads s (decoder H) A l := by
  choose L hL using U.labels hk hf
  let l : Labels B 2 κ κ := twoRecord (fun i => L (r i)) (fun j => L (c j))
  refine ⟨l,fun v t z q hq ht hz => ?_⟩
  have ha := (le_inf hq (ht 0)).trans (hL (r (v 0)) (t 0))
  have hb' := (le_inf hq (ht 1)).trans (hL (c (v 1)) (t 1))
  rcases z with ⟨_|_⟩
  · change q ≤ (central H (t 0) (t 1))ᶜᶜ
    rw [compl_compl]
    exact (U.central_iff ((hq.trans hs).trans hh) (hq.trans hf) ha hb').mpr
      (hz.trans (hb v).1)
  · change q ≤ (central H (t 0) (t 1))ᶜ
    apply le_compl_iff_disjoint_right.mpr
    apply disjoint_iff.mpr
    let b := q ⊓ central H (t 0) (t 1)
    have hq' : b ≤ q := inf_le_left
    have h := hq'.trans hq
    have he := (U.central_iff ((h.trans hs).trans hh) (h.trans hf)
      (hq'.trans ha) (hq'.trans hb')).mp inf_le_right
    exact bot_unique ((le_inf (le_inf (h.trans hs) (hq'.trans hz)) he).trans_eq (hb v).2)

theorem graph_budget (hk : ℵ₀ ≤ κ) {R : ℕ → B} {D : EqValue B S}
    (hm : SectionModels p R D) (a b : S) (hn : p ⊓ D.eq (a*b) (b*a) = ⊥)
    {q : Cardinal.{u}} {t : Bool} (h : Family t p κ R q) :
    Budget p 2 κ κ Bitslot.{u} q := by
  obtain ⟨J,H,hJ,hgroup,_,hc⟩ := h
  refine ⟨J,hJ.le,fun j => decoder (H j),fun A z hz hzp => ?_⟩
  obtain ⟨G,hG,hM,r,c,hb⟩ := section_guest hk hm a b hn A
  let U := Roster.make (D.mix.power G) hG
  have he := (le_inf hzp (hzp.trans (U.model hM))).trans (hc U.A)
  obtain ⟨j,hj⟩ := positivePiece hz he
  obtain ⟨F,hF⟩ := positivePiece hj inf_le_right
  have hs : z ⊓ (⨆ f, arrowTest U.A (H j) f) ⊓ arrowTest U.A (H j) F ≤ z :=
    inf_le_left.trans inf_le_left
  obtain ⟨l,hl⟩ := reads hk U A r c hb (hs.trans hzp) (hgroup j) (F := F) inf_le_right
  exact ⟨j,l,_,hF,hs,hl⟩

theorem lower_of_congruence (hk : ℵ₀ < κ) (h : HypothesisA κ)
    {p : AddRO (Order.succ κ)} (hp : ⊥ < p) {R : ℕ → AddRO (Order.succ κ)}
    {D : EqValue (AddRO (Order.succ κ)) S}
    (hm : SectionModels p R D) (a b : S) (hn : p ⊓ D.eq (a*b) (b*a) = ⊥)
    {q : Cardinal.{u}} {t : Bool} (hf : Family t p κ R q) : Order.succ κ ≤ q := by
  have hu := ((add_square hk h).2.2 p hp).1
  rw [← U_bits_eq_WU (zeroSlot hk.le)] at hu
  exact hu.ge.trans (csInf_le' (graph_budget hk.le hm a b hn hf))

end IU1639.NamedGroup
