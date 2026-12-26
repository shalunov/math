import MaximalLinks1639

/-! Named maps into the ordinary m-torsion subgroup of the small
divisible host. The case m = 0 uses the entire group. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
noncomputable section
open Cardinal IU.Root.Packing IU.Root.Ch17.JointGroups IU.Root.Ch17.JointGroups.Boundary
namespace IU1639.NamedGroup.Abelian
universe u
variable {κ : Cardinal.{u}} {B : Type u} [CompleteBooleanAlgebra B]
    {K : Fiber κ B} {p q r : B} {i : Slot κ}

open scoped commutatorElement
variable {m : ℕ}

theorem image_eq {a b : Target κ m} (h : a.toAdd.val = b.toAdd.val) : a = b :=
  congrArg Multiplicative.ofAdd (Subtype.ext h : a.toAdd = b.toAdd)

theorem embed (K : Fiber κ B) (comm : ∀ x y : K.Point, x*y=y*x)
    (hm : ∀ x : K.Point, x^m = 1) (s : Target κ m ↪ Slot κ) :
    ∃ F, K.p ≤ arrowTest K.A (push (bitHom B) (guestCode s)) F := by
  obtain ⟨R,h⟩ := maximal_links K
  have g := h.1
  refine ⟨relation R s,le_inf (le_inf (le_inf (le_inf ?_ ?_) ?_) ?_) ?_⟩
  · refine le_iInf fun i => le_iInf fun j => over fun _ _ hv =>
      split_rel g hv fun r _ _ x a hx _ he => le_inf (hx.trans (x.typed _)) ?_
    exact le_top.trans (bit_pos (show (guestCode s).1 j from ⟨a,he⟩)).ge
  · exact le_iInf fun i => le_himp_iff.mpr (total_rel h comm hm s i)
  · refine le_iInf fun i => le_iInf fun j => le_iInf fun k => over fun t _ hv =>
      split_rel g (show t ≤ relation R s i j from hv.trans inf_le_left)
        fun r _ hr x a hx ha e =>
      split_rel g (hr.trans (hv.trans inf_le_right)) fun u hu hur y b hy hb f => ?_
    have eq : a = b := image_eq ((g.same hu (g.restrict hur ha) hb).mp
      (Fiber.common (hur.trans hx) hy))
    exact le_top.trans (bit_pos (e.symm.trans ((congrArg s eq).trans f))).ge
  · refine le_iInf fun i => le_iInf fun j => le_iInf fun k => over fun t _ hv =>
      split_rel g (show t ≤ relation R s i k from hv.trans inf_le_left)
        fun r _ hr x a hx ha e =>
      split_rel g (hr.trans (hv.trans inf_le_right)) fun u hu hur y b hy hb f => ?_
    obtain rfl := s.injective (e.trans f.symm)
    have eq := (g.same hu (g.restrict hur ha) hb).mpr rfl
    exact y.only (K.transports eq (hur.trans hx)) hy
  · refine le_iInf fun i => le_iInf fun j => le_iInf fun k =>
      le_iInf fun l => le_iInf fun m => le_iInf fun n => over fun t _ hv => ?_
    have hi : t ≤ relation R s i l := hv.trans (inf_le_left.trans (inf_le_left.trans inf_le_right))
    have hj : t ≤ relation R s j m := hv.trans (inf_le_left.trans inf_le_right)
    have hk : t ≤ relation R s k n := hv.trans inf_le_right
    refine split_rel g hi fun r _ hr x a hx ha ea =>
      split_rel g (hr.trans hj) fun u _ hu y b hy hb eb =>
      split_rel g ((hu.trans hr).trans hk) fun v hv' hvu z c hz hc ec => ?_
    have vr := hvu.trans hu
    have hp := (vr.trans hr).trans (hv.trans (inf_le_left.trans
      (inf_le_left.trans inf_le_left)))
    have hm' := K.evaluate (vr.trans hx) (hvu.trans hy) hp
    have hxy := g.mul (g.restrict vr ha) (g.restrict hvu hb)
    have eq : a*b = c := image_eq ((g.same hv' hxy hc).mp (Fiber.common hm' hz))
    subst l m n
    exact le_top.trans (bit_pos ((graph_mul s a b (s c)).mpr (by rw [eq]))).ge

theorem target_model {V : ℕ → B} (hs : StablePair p V)
    (s : Target κ (GroupLaws.m (decided p V)) ↪ Slot κ) :
    p ≤ modelTest V (push (bitHom B) (guestCode s)) := by
  have hg : bitHom B (groupTest (guestCode s)) = ⊤ := bit_pos (code_group s)
  rw [map_group (bitHom B) (guestCode s)] at hg
  refine le_inf (le_top.trans hg.ge) ?_
  suffices checkedLaws p V s by
    unfold checkedLaws lawsAt at this
    rw [asSet_read,asSet_read,asSet_read] at this
    exact this
  apply (lawsAt_relative _ _ _).mpr
  let H := Target κ (GroupLaws.m (decided p V))
  have ht : ClassTwo H := fun x y z => mul_comm x ⁅y,z⁆
  intro e he
  have hm : GroupModels (decided (p ⊓ V (equationCode e)) V) H := by
    apply (GroupLaws.pair_iff _ ht).mpr
    rw [(hs _ (bot_lt_iff_ne_bot.mpr he) inf_le_left).1]
    exact ⟨fun x => Subtype.ext (mem_killedBy.mp x.toAdd.property),fun x y =>
      by rw [commutatorElement_eq_one_iff_mul_comm.mpr (mul_comm x y),one_pow]⟩
  exact hm e inf_le_right

theorem local_host (hk : ℵ₀ ≤ κ) (V : ℕ → B) (hp : ⊥ < p)
    (ha : p ⊓ nonabelian κ V = ⊥) :
    ∃ q : B, ⊥ < q ∧ q ≤ p ∧ ∃ H : Table κ B, q ≤ modelTest V H ∧
      ∀ A : Table κ B, q ⊓ modelTest V A ≤ ⨆ F, arrowTest A H F := by
  obtain ⟨q,hq,hqp,hs⟩ := stable_exponents V p hp
  let E := decided q V
  let s := toOrdinalSlots (a := κ) (X := Target κ (GroupLaws.m E))
    ((mk_subtype_le _).trans_eq (smallDivisible_card hk))
  refine ⟨q,hq,hqp,_,target_model hs s,fun A => ?_⟩
  let K : Fiber κ B := ⟨A,q ⊓ modelTest V A,inf_le_right.trans inf_le_left,slot_nonempty hk⟩
  have hm : K.p ≤ modelTest V K.A := inf_le_right
  have hc (x y : K.Point) : x*y = y*x := commutatorElement_eq_one_iff_mul_comm.mp
    (K.commutes hm (bot_unique ((inf_le_inf_right _ (inf_le_left.trans hqp)).trans_eq ha)) x y)
  have ht : ClassTwo K.Point := fun x y z => hc x ⁅y,z⁆
  have he : GroupModels E K.Point :=
    fun e h => K.decided_iff hm e (inf_le_left.trans h)
  obtain ⟨F,hF⟩ := embed K hc ((GroupLaws.pair_iff E ht).mp he).1 s
  exact le_iSup_of_le F hF

end IU1639.NamedGroup.Abelian
