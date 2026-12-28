import CountableStage1634

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000
noncomputable section
namespace IU1634.Internal
open IUActualGroundForcing ZFSet MixedBV.Ground MixedBV.Ground.Relative
universe u
variable {M l : ZFSet.{u}}

variable (B : Ground M l) {a X Y L N F D : ZFSet.{u}}

/- In a conflicting family each label carries two countable rows.
Its own positive and forbidden rows are disjoint. Every other
positive row meets its forbidden row. -/
structure Conflicting (M X Y L N : ZFSet.{u}) : Prop where
  literals : X ∈ M
  labels : Ranked M Y
  positive : L ∈ M
  negative : N ∈ M
  width : NumberedRows M Y X L
  negWidth : NumberedRows M Y X N
  disjoint : ∀ y ∈ Y, ∀ x ∈ X, pair y x ∈ L → pair y x ∈ N → False
  meet : ∀ y ∈ Y, ∀ z ∈ Y, y ≠ z → ∃ x ∈ X, pair y x ∈ N ∧ pair z x ∈ L

def Avoids (M L S y : ZFSet.{u}) :=
  ∀ x ∈ M, x ∈ S → ¬ pair y x ∈ L

structure Avoider (M X Y L F : ZFSet.{u}) : Prop where
  mem : F ∈ M
  single : ∀ S y z, pair S y ∈ F → pair S z ∈ F → y = z
  good : ∀ S y, pair S y ∈ F → y ∈ Y ∧ Avoids M L S y
  full : ∀ S ∈ M, S ⊆ X → ∀ y ∈ Y, Avoids M L S y → ∃ z, pair S z ∈ F

include B in
theorem Conflicting.pick (h : Conflicting M X Y L N) :
    ∃ F, Avoider M X Y L F := by
  obtain ⟨V,p⟩ := B.space.power h.literals
  have ym := h.labels.1
  have l := h.positive
  let I := ZFSet.sep (fun S => ∃ y ∈ M, y ∈ Y ∧ Avoids M L S y) V
  have im : I ∈ M := B.sep p.1 (by unfold Avoids; internal_def)
  have rm : relation I Y (Avoids M L) ∈ M := B.rel im ym (by unfold Avoids; internal_def)
  obtain ⟨F,hf,f,s⟩ := Ranked.pick B h.labels im rm (by
    intro S u
    obtain ⟨_,y,_,i,k⟩ := mem_sep.mp u
    exact ⟨y,i,rel_mem.mpr ⟨u,i,k⟩⟩)
  refine ⟨F,hf,fun _ _ _ => func_single f,fun _ _ z => (rel_mem.mp (s z)).2,?_⟩
  intro S sm sub y u d
  obtain ⟨z,t,_⟩ := f.2 S (mem_sep.mpr ⟨(p.2 S).mpr ⟨sm,sub⟩,y,B.transitive ym u,u,d⟩)
  exact ⟨z,t⟩

def Sample (M F D y : ZFSet.{u}) := ∃ S ∈ M, pair S y ∈ F ∧ Width M S omega ∧
  ∀ x ∈ M, x ∈ S → x ∈ D
def Panel (M Y F D : ZFSet.{u}) := ZFSet.sep (Sample M F D) Y

include B in
theorem Avoider.panel (v : StepBound M omega a) (h : Avoider M X Y L F)
    (hy : Y ∈ M) (hd : D ∈ M) (k : Below M D a) :
    Panel M Y F D ∈ M ∧ Below M (Panel M Y F D) a := by
  have f := h.mem
  have w := B.nat
  have pm : Panel M Y F D ∈ M := B.sep hy (by unfold Sample Width Coding; internal_def)
  obtain ⟨V,m,i,t⟩ := v.countable B hd k
  refine ⟨pm,B.image_bound (v.square B) m pm f i h.single ?_⟩
  intro y j
  obtain ⟨_,S,sm,p,u,b⟩ := mem_sep.mp j
  exact ⟨S,(t S).mpr ⟨sm,fun _ z => b _ (B.transitive sm z) z,
    B.decode_width sm B.nat B.natInfinite.1.1 u⟩,p⟩

end IU1634.Internal
