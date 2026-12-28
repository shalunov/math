import IU11121RowsBranchDecision
set_option maxHeartbeats 15000000
set_option maxRecDepth 5500
open IU16410 IU16410.ZFCModel
namespace IU11121.Spectra.FreshRows
open IU11121.ProductSpace IU11121.Extension IU11121.Forcing
open IU11121.Spectra.Recursive.Fresh
noncomputable section
variable {V : ZFCModel.{0}} {j k x y b c u v w a d e f g p q r t s i n l h z o m : V.obj}
variable {S T U A B C D E F G H I J K L X Y Z Q μ ν ρ : V.obj}
variable {W W' : ZFCModel.{0}} {R : RandomOver V W k} {R' : RandomOver V W' l}
variable {α β γ δ M : IU11121.ProductSpace.N V}

open IU11121.Spectra.Recursive
variable {A₁ B₁ C₁ x₁ y₁ v₁ : W.obj}
  {A₂ B₂ C₂ x₂ y₂ v₂ G₂ : W'.obj}


open IU11121.InternalTree
local notation "Iℕ" => IU11121.ProductSpace.N
variable {κ : Measured.Kind} {N Φ P : V.obj}
variable {π τ σ : V.obj}
variable {R : V.obj} {side : Bool}

open IU16410.CohenRealization
variable {O : Forcing.Order V.toSets} {M₀ : Presentation O} {G₀ : Set V.obj}
variable {ι : V.obj → W.obj}

def HeavyFormula (V : ZFCModel.{0}) (N e f A : V.obj) :=
  WordTree V N A ∧ ∀ a X, V.mem a V.omega → V.sub e a → DigitBox V N a e f X →
    ∃ Y B, V.sub Y X ∧ V.sub Y A ∧ ProdSet V.toSets V.two Y B ∧ V.AtMost X B

theorem heavy_formula : UniversalCode (fun M z => HeavyFormula M (z 0) (z 1) (z 2) (z 3)) := by
  unfold HeavyFormula WordTree DigitWord DigitBox
  univCell11121

theorem heavy_iff (std : StandardApp V) (sc : Scale V.toSets Φ N)
    (h : BaseChange V W ι) (df : DigitWord V N e f) {U : W.obj} :
    HeavyTree W (ι N) (ι e) (ι f) U ↔ HeavyFormula W (ι N) (ι e) (ι f) U := by
  have fin (a X) (ma : W.mem a W.omega) (ea : W.sub (ι e) a)
      (box : DigitBox W (ι N) a (ι e) (ι f) X) : FiniteSet W X := by
    obtain ⟨i,mi,rfl⟩ := h.naturals ma
    obtain ⟨Y,hy,fy⟩ := digit_box std sc (a:=⟨i,mi⟩) e f
    have cy := h.box sc.2.1 mi ((h.sub _ _).mp ea) df hy
    rw [W.laws.ext X (ι Y) fun _ => (box _).trans (cy _).symm]
    exact h.finite fy
  have ft : FiniteSet W W.two := by rw [← model_two]; exact (2:Iℕ W).finite
  have nt : number W W.two = 2 := by rw [← model_two,number_val]
  constructor
  · rintro ⟨tree,half⟩
    refine ⟨tree,?_⟩
    intro a X ma ea box
    obtain ⟨Y,sub,yu,sz⟩ := half _ _ ma ea box
    obtain ⟨B,pr⟩ := W.cartesian W.two Y
    have fx := fin _ _ ma ea box
    have fy := fin_sub fx sub
    refine ⟨Y,B,sub,yu,pr,(number_le fx (finite_prod ft fy pr)).mpr ?_⟩
    rw [prod_count ft fy pr,nt]
    exact sz
  rintro ⟨tree,half⟩
  refine ⟨tree,?_⟩
  intro a X ma ea box
  obtain ⟨Y,B,sub,yu,pr,le⟩ := half _ _ ma ea box
  have fx := fin _ _ ma ea box
  have fy := fin_sub fx sub
  have sz := (number_le fx (finite_prod ft fy pr)).mp le
  rw [prod_count ft fy pr,nt] at sz
  exact ⟨Y,sub,yu,sz⟩

theorem local_heavy (std : StandardApp V) (sc : Scale V.toSets Φ N)
    (P : Presentation O) (g : Generic O G₀) (df : DigitWord V N e f)
    (heavy : HeavyTree (extension P g) (check P g N) (check P g e) (check P g f) (g.name τ)) :
    ∃ p ∈ G₀, ForcesHeavy P p N e f τ := by
  obtain ⟨φ,sat⟩ := heavy_formula
  obtain ⟨x,cx⟩ := labels_total V P.carrier N
  obtain ⟨y,cy⟩ := labels_total V P.carrier e
  obtain ⟨z,cz⟩ := labels_total V P.carrier f
  let s := push x (push y (push z (V.env τ)))
  have eq (G) (g' : Generic O G) : φ.holds g'.mem (g'.name ∘ s) ↔
      HeavyTree (extension P g') (check P g' N) (check P g' e) (check P g' f) (g'.name τ) := by
    refine (sat _ (normalized P g') _).trans ?_
    refine Iff.trans ?_ (heavy_iff std sc (ground_change P g') df (U:=g'.name τ)).symm
    have pairs : (g'.name x,g'.name y,g'.name z) = (check P g' N,check P g' e,check P g' f) :=
      Prod.ext (check_eq P g' cx).symm (Prod.ext (check_eq P g' cy).symm (check_eq P g' cz).symm)
    exact iff_of_eq (congrArg (fun l : g'.Domain × g'.Domain × g'.Domain =>
      HeavyFormula (extension P g') l.1 l.2.1 l.2.2 (g'.name τ)) pairs)
  obtain ⟨p,mp,force⟩ := (g.truth s φ).mp ((eq _ g).mpr heavy)
  exact ⟨p,mp,fun G g' m => (eq G g').mp ((g'.truth s φ).mpr ⟨p,m,force⟩)⟩

end
end IU11121.Spectra.FreshRows
