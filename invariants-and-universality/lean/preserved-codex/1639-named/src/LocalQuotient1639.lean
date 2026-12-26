import SmallSections1639
import NewGuestLower1639

/-! Ordinary quotients on individual nonzero pieces. An identity holding
on its inclusion piece descends to that piece's quotient, independently
of any simultaneous decision of the other identities. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
noncomputable section
open Cardinal IU.Root.Packing IU.Root.Ch17.JointGroups IU.Root.Ch17.JointGroups.Boundary
open scoped commutatorElement
namespace IU1639.NamedGroup
universe u
variable {B S : Type u} [CompleteBooleanAlgebra B] [Group S]
    {p r : B} {V : ℕ → B} {D : EqValue B S}

def con (p : B) (D : EqValue B S) : Con S where
  r x y := p ≤ D.eq x y
  iseqv := ⟨fun x => le_top.trans (D.refl x).ge,fun {x y} h => h.trans_eq (D.symm x y),
    fun {_ _ _} h k => (le_inf h k).trans (D.trans _ _ _)⟩
  mul' h k := (le_inf h k).trans (D.mul _ _ _ _)

theorem project_eq (p : B) (D : EqValue B S) (x y : S) :
    (con p D).mk' x = (con p D).mk' y ↔ p ≤ D.eq x y := (con p D).eq

theorem project_triple (p : B) (D : EqValue B S) (x y z : S) :
    ⁅⁅(con p D).mk' x,(con p D).mk' y⁆,(con p D).mk' z⁆ = 1 ↔ p ≤ D.eq ⁅⁅x,y⁆,z⁆ 1 := by
  rw [← project_eq,map_commutatorElement,map_commutatorElement,map_one]

theorem project_models (hm : SectionModels p V D) (hr : r ≤ p) :
    GroupModels (decided r V) (con r D).Quotient := by
  intro e he v
  choose x hx using fun i => (Con.mk'_surjective (c := con r D)) (v i)
  have heq := (project_eq r D _ _).mpr ((le_inf hr he).trans (hm e x))
  rw [GroupWord.eval_map,GroupWord.eval_map,show (con r D).mk' ∘ x = v from funext hx] at heq
  exact heq

theorem separates {x y : S} (hp : ⊥ < r) (hr : r ≤ p) (hn : p ⊓ D.eq x y = ⊥) :
    ¬r ≤ D.eq x y := fun h => hp.not_ge ((le_inf hr h).trans_eq hn)

theorem cube_laws (hm : SectionModels p V D)
    (he : ∀ x y : S, p ≤ D.eq ⁅⁅x,y⁆,y⁆ 1) (x y z : S)
    (hn : p ⊓ D.eq ⁅⁅x,y⁆,z⁆ 1 = ⊥) {H : Type u} [Group H]
    (hH : ∀ x y : H, ⁅⁅x,y⁆,y⁆ = 1) (h₃ : ∀ x : H, x ^ (3:ℕ) = 1) :
    GroupModels (active p V) H := by
  intro e he' v
  let b := p ⊓ V (equationCode e)
  have hb : ⊥ < b := bot_lt_iff_ne_bot.mpr he'
  have hp : b ≤ p := inf_le_left
  let c := con b D
  have ht (a d : c.Quotient) : ⁅⁅a,d⁆,d⁆ = 1 := by
    obtain ⟨u,rfl⟩ := (Con.mk'_surjective (c := c)) a
    obtain ⟨w,rfl⟩ := (Con.mk'_surjective (c := c)) d
    exact (project_triple b D u w w).mpr (hp.trans (he u w))
  have hne : ⁅⁅c.mk' x,c.mk' y⁆,c.mk' z⁆ ≠ 1 :=
    fun h => separates hb hp hn ((project_triple b D x y z).mp h)
  exact GroupThree.transfer ht _ _ _ hne (project_models hm hp) hH h₃ e inf_le_right v

def checked (B S : Type u) [CompleteBooleanAlgebra B] [Group S] : EqValue B S where
  eq x y := bit B (x = y)
  refl _ := bit_pos rfl
  symm x y := congrArg (bit B) (propext eq_comm)
  trans x y z := by
    refine split_bit inf_le_left fun h : x = y => ?_
    subst y
    exact inf_le_right
  mul x y z w := by
    refine split_bit inf_le_left fun h : x = y => split_bit inf_le_right fun e : z = w => ?_
    subst y w
    exact le_top.trans (bit_pos rfl).ge
  inv x y := split_bit le_rfl fun h => le_top.trans (bit_pos (congrArg Inv.inv h)).ge

theorem checked_models (h : GroupModels (active p V) S) : SectionModels p V (checked B S) := by
  intro e v
  by_cases hx : p ⊓ V (equationCode e) = ⊥
  · exact hx.le.trans bot_le
  exact le_top.trans (bit_pos (h e hx v)).ge

theorem active_cover {κ : Cardinal.{u}} {I : Type u} {Y : I → Type u} [∀ i, Group (Y i)]
    (h : Detects p κ V Y) : GroupCover κ (active p V) Y := by
  intro G _ hG hE
  obtain ⟨i,s,hs,_,f,hf⟩ := h G hG _ (checked_models hE)
  exact ⟨i,f,fun a b e => same_bit ((hf a b).mp e) hs⟩

end IU1639.NamedGroup
