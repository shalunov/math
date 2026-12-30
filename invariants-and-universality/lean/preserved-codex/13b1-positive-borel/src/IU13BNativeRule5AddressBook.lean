import IU13BNativeRule5AddressStock
import IU13BNativeRule5DeriveMasks

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 8000000

open IU16410 IU16410.ZFCModel IU13B1.Large
namespace IU13B1.RankClock.Rule5.Scope
open _root_.IU13B1.RankClock.Rule5.Frame
variable {V : ZFCModel.{0}}


/-- For the selected τ, all thirteen local constants and all internal
indices i < q fit into one dictionary. Only δ itself is read globally. -/
theorem address_book_dictionary
    {δ H τ U Pool Names EncName Var namedδ Global P Raw q Par : V.obj}
    (d : Inaccessible V δ) (h : levels V δ H) (td : V.mem τ δ)
    (ha : Inaccessible V τ) (tu : V.isTrans U) (du : V.mem δ U)
    (incl : V.sub (V.app H δ) U) (pool : V.sub (V.app H δ) Pool)
    (stock : FiniteNames V EncName Pool Names) (book : AddressBook V EncName Var namedδ)
    (gl : ∀ j x, V.atPair Global j x ↔ j = namedδ ∧ x = δ)
    (sy : Frame.Syntax V P Raw) (qw : V.mem q V.omega)
    (pr : V.mem Par (V.app H τ)) (vr : V.mem Var (V.app H τ))
    (er : V.mem EncName (V.app H τ)) :
    ∃ Nm, V.mem Nm Names ∧
      (∀ j x, V.atPair Nm j x → V.mem x (V.app H τ) ∨ x = τ) ∧
      Frame.Variables V Var Nm Global ∧
      Dictionary V U Var Nm Global Par (V.app H V.omega) q τ (V.power P)
        (Frame.child V) (Frame.masks V) EncName namedδ δ := by
  have od := d.1.1
  have rank := h.ordinals od (below_top td)
  have ωr := rank _ ha.2.1
  have nat (i) (iw : V.mem i V.omega) := rank _ (ha.1.1.1 _ ha.2.1 _ iw)
  have stamp : V.mem (V.app H V.omega) (V.app H τ) :=
    (h.2 _ (below_top td) _).mpr ⟨V.omega,ha.2.1,fun _ m => m⟩
  obtain ⟨W,w⟩ := h.restrict od td
  obtain ⟨P',prod,pw,ch,ma⟩ := derived_masks_rank ha w
  have eq : P' = P := V.laws.ext _ _ (fun t => (prod t).trans (sy.1 t).symm)
  subst P'
  rw [← h.agree w od (below_top td) (at_top _ _)] at pw ch ma
  let good (x) := V.mem x (V.app H τ) ∨ x = τ
  have localPool (x) (gx : good x) : V.mem x Pool :=
    pool _ (gx.elim (fun m => h.mono od (at_top _ _) td _ m)
      (fun e => e.symm ▸ h.ordinals od (at_top _ _) _ td))
  have localScope (x) (gx : good x) : V.mem x U :=
    gx.elim (fun m => incl _ (h.mono od (at_top _ _) td _ m))
      (fun e => e.symm ▸ tu _ du _ td)
  let xs : List V.obj := [V.omega,V.empty,V.one,Par,Var,V.app H V.omega,q,τ,V.power P,
    Frame.child V,Frame.masks V,EncName,namedδ]
  have constants : ∀ x, x ∈ xs → good x := by
    intro x hx
    simp only [xs,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact .inl ωr
    · exact .inl (nat _ V.laws.infinity.1.1)
    · exact .inl (nat _ (V.laws.infinity.1.2 _ V.laws.infinity.1.1))
    · exact .inl pr
    · exact .inl vr
    · exact .inl stamp
    · exact .inl (nat _ qw)
    · exact .inr rfl
    · exact .inl pw
    · exact .inl ch
    · exact .inl ma
    · exact .inl er
    · exact .inl (nat _ book.globalNat)
  obtain ⟨Nm,mem,bound,vars,global,index,named⟩ :=
    address_book_values du stock book gl qw good localPool localScope
      (fun i iq => .inl (nat i (V.omega_ord.1 _ qw _ iq))) xs constants
  exact ⟨Nm,mem,bound,vars,
    named _ (by simp [xs]),named _ (by simp [xs]),named _ (by simp [xs]),
    named _ (by simp [xs]),named _ (by simp [xs]),named _ (by simp [xs]),
    named _ (by simp [xs]),named _ (by simp [xs]),named _ (by simp [xs]),
    named _ (by simp [xs]),named _ (by simp [xs]),named _ (by simp [xs]),
    named _ (by simp [xs]),global,index⟩

end IU13B1.RankClock.Rule5.Scope
