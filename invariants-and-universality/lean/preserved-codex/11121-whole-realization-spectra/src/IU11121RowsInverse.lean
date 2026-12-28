import IU11121RowsSparse
import IU11122CutNames
set_option maxHeartbeats 15000000
set_option maxRecDepth 5500
open IU16410 IU16410.ZFCModel
namespace IU11121.Spectra.FreshRows
open IU11121.ProductSpace IU11121.Extension IU11121.Forcing
open IU11121.Spectra.Recursive.Fresh
noncomputable section
variable {V : ZFCModel.{0}} {j k x y b c u v w a d e f g p q r t s i n l h z o m : V.obj}
variable {S T U A B C D E F I J K L X Y Z Q μ ν ρ : V.obj}
variable {W W' : ZFCModel.{0}} {R : RandomOver V W k} {R' : RandomOver V W' l}
variable {α β γ δ M : N V}

open IU11121.Spectra.Recursive
variable {A₁ B₁ C₁ x₁ y₁ v₁ : W.obj}
  {A₂ B₂ C₂ x₂ y₂ v₂ G₂ : W'.obj}


def InverseFormula : Formula :=
  .all (.all (.all (.imp (Syntax.entry 3 2 0) (.imp (Syntax.entry 3 1 0) (.eq 2 1)))))

def InverseGraph (V : ZFCModel.{0}) (f : V.obj) :=
  ∀ i j y, V.atPair f i y → V.atPair f j y → i = j

theorem inverse_holds (V : ZFCModel.{0}) (ρ : ℕ → V.obj) :
    InverseFormula.holds V.mem ρ ↔ InverseGraph V (ρ 0) := by
  simp only [InverseFormula,InverseGraph,Syntax.holds_entry V.toSets _ V.laws,Formula.holds,push]

theorem reverse_graph (m : V.Map f I J) (inj : V.InjOn f I) : InverseGraph V f := by
  intro i j _ a b
  exact inj i j (pair_domain m a).1 (pair_domain m b).1 ((map_at m a).trans (map_at m b).symm)

def Possible (V : ZFCModel.{0}) (C E p τ i y r : V.obj) :=
  V.mem r C ∧ ∃ q, q = V.ordered i y ∧ IU11122.Step V C E p τ q r

theorem dPossible (V : ZFCModel.{0}) (C E p τ i y r : Nat) :
    V.D (fun z => Possible V (z C) (z E) (z p) (z τ) (z i) (z y) (z r)) :=
  (D.atom V r C).both (D.some ((D.orderedEq V 0 (i+1) (y+1)).both
    (IU11122.dStep V (C+1) (E+1) (p+1) (τ+1) 0 (r+1))))

variable {ord : Forcing.Order V.toSets} (A : Presentation ord) {G : Set V.obj}
    (gen : Generic ord G) {τ : V.obj}
local notation "𝓔" => extension A gen
local notation "ι" => check A gen

theorem inverse_condition (inv : InverseGraph 𝓔 (gen.name τ)) :
    ∃ p ∈ G, ∀ {H} (h : Generic ord H), p ∈ H → InverseGraph (extension A h) (h.name τ) := by
  have ok := (inverse_holds 𝓔 (gen.name ∘ V.env τ)).mpr inv
  obtain ⟨p,gp,hp⟩ := (satisfaction A gen InverseFormula _).mp ok
  refine ⟨p,gp,?_⟩
  intro H h hmem
  exact (inverse_holds (extension A h) (h.name ∘ V.env τ)).mp
    ((satisfaction A h InverseFormula _).mpr ⟨p,hmem,hp⟩)

theorem possible_truth (gp : p ∈ G) :
    (∃ r ∈ G, Possible V A.carrier A.edges p τ i y r) ↔
      (𝓔).atPair (gen.name τ) (ι i) (ι y) := by
  obtain ⟨D,hD⟩ := IU11122.family_exists V A.carrier A.edges p τ (V.ordered i y)
  unfold Sets.atPair
  have he : ι (V.ordered i y) = (𝓔).ordered (ι i) (ι y) := old_ordered A gen i y
  rw [← he]
  refine Iff.trans ?_ (IU11122.family_truth A hD gen gp)
  apply exists_congr
  intro r
  refine and_congr_right fun _ => ?_
  rw [hD]
  exact ⟨fun ⟨h,_,e,t⟩ => ⟨h,e ▸ t⟩,fun ⟨h,t⟩ => ⟨h,_,rfl,t⟩⟩

end
end IU11121.Spectra.FreshRows
