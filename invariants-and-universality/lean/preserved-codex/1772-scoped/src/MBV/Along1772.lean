import MBV.Slots1772
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 1800000
noncomputable section
universe u
namespace MixedBV
open Set Cardinal Ordinal Order EastonGround
variable {P V W : Type u} [Preorder P]
local notation "B" => PosetRO P

structure PartialLabels (P V W : Type u) [Preorder P] where
  a : W → V → PosetRO P
  single : ∀ i y z, y ≠ z → Disjoint (a i y) (a i z)
  once : ∀ y i j, i ≠ j → Disjoint (a i y) (a j y)
namespace PartialLabels
variable (t : PartialLabels P V W) (H : BooleanSimpleGraph (PosetRO P) V)
def traceGraph : BooleanSimpleGraph B W where
  bit i j := ⨆ x, ⨆ y, t.a i x ⊓ t.a j y ⊓ H.bit x y
  symm i j := by
    rw [iSup_comm]
    exact iSup_congr fun y => iSup_congr fun x => by rw [inf_comm (t.a i x),H.symm]
  loopless i := by
    apply bot_unique
    refine iSup_le fun x => iSup_le fun y => ?_
    rcases eq_or_ne x y with rfl|ne
    · exact inf_le_right.trans_eq (H.loopless x)
    exact inf_le_left.trans (disjoint_iff_inf_le.1 (t.single i x y ne))

theorem trace_on {d : B} {i j : W} {x y : V} (hx : d ≤ t.a i x) (hy : d ≤ t.a j y) :
    d ⊓ (t.traceGraph H).bit i j = d ⊓ H.bit x y := by
  apply le_antisymm
  · change d ⊓ (⨆ u, ⨆ v, t.a i u ⊓ t.a j v ⊓ H.bit u v) ≤ _
    rw [inf_iSup_eq]
    refine iSup_le fun u => ?_
    rw [inf_iSup_eq]
    refine iSup_le fun v => ?_
    rcases eq_or_ne x u with rfl|ne
    · rcases eq_or_ne y v with rfl|ne
      · exact inf_le_inf le_rfl inf_le_right
      exact ((inf_le_inf hy (inf_le_left.trans inf_le_right)).trans
        (disjoint_iff_inf_le.1 (t.single j y v ne))).trans bot_le
    exact ((inf_le_inf hx (inf_le_left.trans inf_le_left)).trans
      (disjoint_iff_inf_le.1 (t.single i x u ne))).trans bot_le
  · exact le_inf inf_le_left (le_iSup_of_le x (le_iSup_of_le y
      (inf_le_inf (le_inf hx hy) le_rfl)))

theorem read_map {G : BooleanSimpleGraph B W} {c : B} (f : W → V → B)
    (tot : ∀ x, c ≤ ⨆ y, f x y)
    (single : ∀ x y z, y ≠ z → c ⊓ f x y ⊓ f x z = ⊥)
    (inj : ∀ x y z, x ≠ y → c ⊓ f x z ⊓ f y z = ⊥)
    (sign : ∀ x y z w, c ⊓ f x z ⊓ f y w ⊓ G.bit x y =
        c ⊓ f x z ⊓ f y w ⊓ H.bit z w)
    (listed : ∀ x z, c ⊓ f x z ≤ ⨆ i, t.a i z) :
    ∃ g, MapAt c G (t.traceGraph H) g := by
  let g (x i : W) := ⨆ z, f x z ⊓ t.a i z
  refine ⟨g,?_,?_,?_,?_⟩
  · intro x
    apply (le_inf le_rfl (tot x)).trans
    rw [inf_iSup_eq]
    apply iSup_le
    intro z
    apply (le_inf inf_le_right (listed x z)).trans
    rw [inf_iSup_eq]
    exact iSup_mono fun i => le_iSup (fun u => f x u ⊓ t.a i u) z
  · intro x i j ne
    apply bot_unique
    unfold g
    rw [inf_iSup_eq c,iSup_inf_eq]
    refine iSup_le fun u => ?_
    rw [inf_iSup_eq]
    refine iSup_le fun v => ?_
    rcases eq_or_ne u v with rfl|h
    · exact (inf_le_inf (inf_le_right.trans inf_le_right) inf_le_right).trans
        (disjoint_iff_inf_le.1 (t.once u i j ne))
    exact (inf_le_inf (inf_le_inf le_rfl inf_le_left) inf_le_left).trans (single x u v h).le
  · intro x y i ne
    apply bot_unique
    unfold g
    rw [inf_iSup_eq c,iSup_inf_eq]
    refine iSup_le fun u => ?_
    rw [inf_iSup_eq]
    refine iSup_le fun v => ?_
    rcases eq_or_ne u v with rfl|h
    · exact (inf_le_inf (inf_le_inf le_rfl inf_le_left) inf_le_left).trans (inj x y u ne).le
    exact (inf_le_inf (inf_le_right.trans inf_le_right) inf_le_right).trans
      (disjoint_iff_inf_le.1 (t.single i u v h))
  · intro x y i j
    unfold g
    simp only [inf_iSup_eq c,iSup_inf_eq]
    apply iSup_congr
    intro u
    simp only [inf_iSup_eq,iSup_inf_eq]
    apply iSup_congr
    intro v
    let d := c ⊓ (f x u ⊓ t.a i u) ⊓ (f y v ⊓ t.a j v)
    have hd : d ≤ c ⊓ f x u ⊓ f y v :=
      inf_le_inf (inf_le_inf le_rfl inf_le_left) inf_le_left
    have eq := congrArg (d ⊓ ·) (sign x y u v)
    rw [← inf_assoc d _ (G.bit x y),← inf_assoc d _ (H.bit u v),inf_eq_left.mpr hd] at eq
    exact eq.trans (t.trace_on H (d := d) (x := u) (y := v)
      (inf_le_left.trans (inf_le_right.trans inf_le_right)) (inf_le_right.trans inf_le_right)).symm

#print axioms trace_on
#print axioms read_map
end PartialLabels
end MixedBV
end
