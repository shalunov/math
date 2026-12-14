module

public import Encoder
public import Coordinates

/-! The graph with missing edges corresponding to mutual containment. -/
@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 860000
noncomputable section
namespace Index
open Module Spectral
open scoped Classical
variable {F V K X E : Type*} [Field F] [AddCommGroup V] [Module F V]
    [Field K] [AddCommGroup X] [Module K X] [AddCommGroup E] [Module K E] {d b : ℕ}

def incidence (F V : Type*) [Field F] [AddCommGroup V] [Module F V] (d : ℕ) :
    Graph (Node F V d) where
  knows i j := i ≠ j ∧ ¬ i.val.cross j.val
  symm i j h := ⟨h.1.symm,fun h' => h.2 ⟨h'.2,h'.1⟩⟩
  irrefl i h := h.1 rfl

lemma cross_distinct (hd : 0 < d) {i j : Node F V d} (h : i.val.cross j.val) :
    i ≠ j := by
  rintro rfl
  have hh : i.val.X = ⊥ := by
    rw [← i.val.split.inf_eq_bot,inf_eq_left.mpr h.1]
  have he := i.property
  rw [Frame.size,hh,finrank_bot] at he
  omega

instance finiteFrame [Finite V] : Finite (Frame F V) := by
  refine Finite.of_injective (fun P : Frame F V => ((P.X : Set V),(P.Y : Set V))) ?_
  intro A B h
  have he := Prod.mk.inj h
  exact Frame.ext (SetLike.coe_injective he.1) (SetLike.coe_injective he.2)

lemma finiteGroup [Finite V] : Finite (GroupOf F V) :=
  Finite.of_injective (fun e : GroupOf F V => (e : V → V))
    (fun _ _ he => LinearEquiv.ext (fun x => congrFun he x))

namespace Blocks
variable (u : Blocks (incidence F V d) K X E)

def asFit (hd : 0 < d) (hb : finrank K X = b) : Fit F V d K E b where
  piece i := LinearMap.range (u.right i)
  rank i := by
    have h : Function.LeftInverse (u.left i) (u.right i) := LinearMap.congr_fun (u.same i)
    rw [LinearMap.finrank_range_of_inj h.injective,hb]
  separate i := by
    have ha : (⨆ j : Node F V d, ⨆ _ : i.val.cross j.val, LinearMap.range (u.right j)) ≤
        LinearMap.ker (u.left i) := by
      apply iSup_le
      intro j
      apply iSup_le
      intro hc
      have hz := u.kill i j (cross_distinct hd hc) (fun he => he.2 hc)
      rintro _ ⟨x,rfl⟩
      exact LinearMap.congr_fun hz x
    refine Disjoint.mono_right ha ?_
    apply Submodule.disjoint_def.mpr
    rintro _ ⟨x,rfl⟩ hx
    have he : u.left i (u.right i x) = x := LinearMap.congr_fun (u.same i) x
    have hx0 : x = 0 := he.symm.trans hx
    rw [hx0,map_zero]

end Blocks
end Index
