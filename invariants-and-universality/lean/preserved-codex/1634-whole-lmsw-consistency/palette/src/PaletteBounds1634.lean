import PaletteBits1634
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2500000
namespace IU1634.Native
open IU16410 (ZFCModel ordered_inj)
open IU16410.CohenRealization IU16410.ZFCModel IU11121.Forcing
open IU16410.Construct (join join_iff join_bound)
noncomputable section
namespace Palette
open Lock
variable {V : ZFCModel.{0}} {T B k K A d r i p q t : V.obj}

variable {X Y Z H C R S L F O W u j m x y z : V.obj}
open IU1634.Native.Canvas.System
open IU1634.Native.Face (totalize Within Ranks rankAt ranks)
variable {e f l h n a b c : V.obj}

theorem maximum (b : V.Product V.omegaTwo V.omegaTwo B) :
    ∃ M, V.Map M B V.omegaTwo ∧ ∀ x y, V.mem x V.omegaTwo → V.mem y V.omegaTwo →
      let a := val2 V M x y
      Within V a x ∧ Within V a y ∧ (a = x ∨ a = y) := by
  obtain ⟨R,r⟩ := V.defineRel B V.omegaTwo (fun t a =>
    Within V a (π₀ V t) ∧ Within V a (π₁ V t) ∧ (a = π₀ V t ∨ a = π₁ V t)) (by cells1634)
  obtain ⟨M,m,s⟩ := select r (by
    intro t ht
    obtain ⟨x,y,hx,hy,rfl⟩ := (b _).mp ht
    rw [π₀_pair,π₁_pair]
    rcases Face.larger (inf_two V).1.1 hx hy with h|h
    · exact ⟨x,hx,(V.mem_succ _ _).mpr (.inr rfl),h,.inl rfl⟩
    exact ⟨y,hy,h,(V.mem_succ _ _).mpr (.inr rfl),.inr rfl⟩)
  refine ⟨_,m,?_⟩
  intro x y hx hy
  have t := pair_of b hx hy
  have j := s _ t
  simp only [π₀_pair,π₁_pair] at j
  dsimp only [val2]
  rw [ev_map m t]
  exact j

theorem roof (b : V.Product V.omegaTwo V.omegaTwo B) (fm : V.Map f B V.omegaTwo) :
    ∃ t, V.Map t V.omegaTwo V.omegaTwo ∧ ∀ a, V.mem a V.omegaTwo →
      ∀ x y, Within V a x → Within V a y → V.mem (val2 V f x y) (V.ev t a) := by
  obtain ⟨R,r⟩ := V.defineRel V.omegaTwo V.omegaTwo (fun a z => ∀ x y,
    Within V a x → Within V a y → V.mem (val2 V f x y) z) (by cells1634)
  obtain ⟨t,m,g⟩ := select r (by
    intro a ha
    have d := Face.within_sub (inf_two V).1.1 ha
    have w := Face.within_bound (inf_one V) V.laws.omegaTwo_spec ha
    obtain ⟨X,h⟩ := V.cartesian (V.succ a) (V.succ a)
    have j : V.sub X B := by
      intro p hp
      obtain ⟨x,y,hx,hy,rfl⟩ := (h _).mp hp
      exact pair_of b (d _ hx) (d _ hy)
    obtain ⟨Y,e,s⟩ := image_sub (F:=V.ev f) (fun i => (DF.const _ f).ev i)
      X V.omegaTwo (fun _ hi => ev_mem fm (j _ hi))
    have t : V.sub Y V.omegaTwo := by
      intro i hi
      obtain ⟨p,hp,rfl⟩ := (e _).mp hi
      exact ev_mem fm (j _ hp)
    obtain ⟨z,hz,c⟩ := Canvas.regular (inf_one V) V.laws.omegaTwo_spec t
      (IU16410.ZFCModel.trans s (product_low h (inf_one V) w w))
    exact ⟨_,hz,fun _ _ hx hy => c _ ((e _).mpr ⟨_,pair_of h hx hy,rfl⟩)⟩)
  exact ⟨_,m,fun _ ha => by rw [ev_map m ha]; exact g _ ha⟩
end Palette
end
end IU1634.Native
