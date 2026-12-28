import PaletteBounds1634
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
variable {I J U M : V.obj}

abbrev tag (V : ZFCModel.{0}) (t l x : V.obj) := V.ordered x (V.ordered (V.ev t x) (V.ev l x))

theorem label (b : V.Product V.omegaTwo V.omegaTwo B) (u : V.Product V.omegaTwo B U)
    (s : V.Map I U V.omegaTwo) (j : ∀ x, V.mem x U → V.ev J (V.ev I x) = x)
    (tm : V.Map t V.omegaTwo V.omegaTwo) (lm : V.Map l V.omegaTwo V.omegaTwo) :
    ∃ q, V.Map q V.omegaTwo V.omegaTwo ∧ ∀ x, V.mem x V.omegaTwo →
      V.ev J (V.ev q x) = tag V t l x := by
  have h (x) (hx : V.mem x V.omegaTwo) : V.mem (tag V t l x) U :=
    pair_of u hx (pair_of b (ev_mem tm hx) (ev_mem lm hx))
  obtain ⟨q,m,c⟩ := V.func V.omegaTwo V.omegaTwo (fun x => V.ev I (tag V t l x))
    (by cells1634) (fun _ hx => ev_mem s (h _ hx))
  exact ⟨_,m,fun _ hx => by rw [c _ hx,j _ (h _ hx)]⟩

abbrev test (V : ZFCModel.{0}) (M H F X Y z : V.obj) :=
  let i := val2 V M (π₀ V X) (π₀ V Y)
  let k := val2 V F (π₁ V (π₁ V X)) (π₁ V (π₁ V Y))
  (i = π₀ V X → Within V (π₀ V (π₁ V X)) z ∧ rankAt V H (π₀ V (π₁ V X)) z = k) ∧
  (i = π₀ V Y → Within V (π₀ V (π₁ V Y)) z ∧ rankAt V H (π₀ V (π₁ V Y)) z = k)

theorem palette_two (hp : Base V T) (b : V.Product V.omegaTwo V.omegaTwo B) :
    ∃ F, Universal V B V.omegaTwo F := by
  obtain ⟨U,u⟩ := V.cartesian V.omegaTwo B
  obtain ⟨I,J,s,j⟩ := inverse (product_low u (inf_two V) (V.refl_bound _) (square (inf_two V) b))
  obtain ⟨M,mm,m⟩ := maximum b
  obtain ⟨H,h⟩ := ranks (inf_one V) V.laws.omegaTwo_spec
  obtain ⟨F,_,a⟩ := palette_one hp b
  let D := fun x y z => test V M H F (V.ev J x) (V.ev J y) z
  have d : Internal3 V D := by
    intro X C x y z v w e
    dsimp only [D,test]
    repeat first | assumption | apply DP.both | apply DP.imp | apply DP.mem | apply DP.eq | apply DF.const | apply DF.ev | apply DF.succ | apply DF.ordered | apply fieldDF _ false | apply fieldDF _ true
  apply decoder b (inf_sub (inf_two V) _ V.laws.infinity.1.1) d
  intro f fm
  obtain ⟨t,tm,g⟩ := roof b fm
  obtain ⟨A,am,c⟩ := V.func B V.omegaOne (fun p => rankAt V H (V.ev t (V.ev M p)) (V.ev f p))
    (by cells1634) (by
      intro p hp
      obtain ⟨x,y,hx,hy,rfl⟩ := (b _).mp hp
      obtain ⟨v,w,_⟩ := m _ _ hx hy
      have k := ev_mem mm (pair_of b hx hy)
      exact h.mem (ev_mem tm k) ((V.mem_succ _ _).mpr (.inl (g _ k _ _ v w))))
  obtain ⟨l,r,lm,rm,p⟩ := a _ am
  obtain ⟨L,o,v⟩ := label b u s j tm lm
  obtain ⟨R,q,w⟩ := label b u s j tm rm
  refine ⟨_,_,o,q,?_⟩
  intro x y hx hy z _
  have hh := pair_of b hx hy
  obtain ⟨e,a,k⟩ := m _ _ hx hy
  have i := ev_mem mm hh
  have l₀ : Within V (V.ev t (val2 V M x y)) (val2 V f x y) :=
    (V.mem_succ _ _).mpr (.inl (g _ i _ _ e a))
  have eq := (p _ _ hx hy).trans (c _ hh)
  dsimp only [D,test]
  rw [v _ hx,w _ hy]
  simp only [tag,π₀_pair,π₁_pair,eq]
  constructor
  · intro u
    have r₀ : Within V (V.ev t (val2 V M x y)) z ∧
        rankAt V H (V.ev t (val2 V M x y)) z = rankAt V H (V.ev t (val2 V M x y)) (val2 V f x y) := by
      rcases k with k|k
      · have z := u.1 k; exact (show ∀ i, val2 V M x y = i → Within V (V.ev t i) _ ∧ rankAt V H (V.ev t i) _ = _ → _ from fun i hi hi₁ => by subst i; exact hi₁) _ k z
      have z := u.2 k; exact (show ∀ i, val2 V M x y = i → Within V (V.ev t i) _ ∧ rankAt V H (V.ev t i) _ = _ → _ from fun i hi hi₁ => by subst i; exact hi₁) _ k z
    exact (h _ (ev_mem tm i)).2 _ _ r₀.1 l₀ r₀.2
  rintro rfl
  change (val2 V M x y = x → _ ∧ _ = rankAt V H (V.ev t (val2 V M x y)) _) ∧
    (val2 V M x y = y → _ ∧ _ = rankAt V H (V.ev t (val2 V M x y)) _)
  constructor <;> intro k <;> rw [k] <;> exact ⟨by rw [k] at l₀; exact l₀,rfl⟩
end Palette
end
end IU1634.Native
