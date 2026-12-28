import IU11121RowsPrefixInclusion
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


open IU16410.CohenRealization
variable {O : Forcing.Order V.toSets} {M₀ : Presentation O} {G₀ : Set V.obj}
variable {ι : V.obj → W.obj}

open IU11121.InternalTree
variable {D₀ : MeasuredIteration V Z J} {H₁ T₁ E₁ : W.obj}

variable {φ ψ : Formula} {σ : ℕ → V.obj}

local notation "Iℕ" => IU11121.ProductSpace.N
variable {κ : Measured.Kind} {Φ N car : V.obj} {book : ScaleBook D₀}

variable {R : V.obj} {st : Forcing.Stage V.toSets}

variable {X₀ S₀ B₀ F₀ p₀ h₀ a₀ p₁ S₁ B₁ F₁ h₁ a₁ : V.obj}

variable {P : Presentation O} {τ : V.obj}

theorem Labelled.inside (lab : Labelled P K p τ q B L)
    (gen : Generic O G₀) (gq : q ∈ G₀)
    (bc : BaseChange V W ι)
    (hits : ∀ n, V.mem n V.omega → ∀ w, V.mem w (V.app B n) → (W.mem (ι w) H₁ ↔ w ∈ G₀)) :
    ∃ a, W.Map a (ι V.omega) (ι K) ∧ ∀ n, V.mem n V.omega →
      ∃ y, W.app a (ι n) = ι y ∧
        (extension P gen).app (gen.name τ) (check P gen n) = check P gen y := by
  obtain ⟨_,ml⟩ := lab.codes
  obtain ⟨R,rr⟩ := W.relate (ι V.omega) (ι K) (push (ι B) (push (ι L) (W.env H₁)))
    (fun z => ∃ F l w, W.atPair (z 2) (z 0) F ∧ W.atPair (z 3) (z 0) l ∧
      W.mem w F ∧ W.mem w (z 4) ∧ W.atPair l w (z 1)) (by sets16410)
  obtain ⟨a,m,e⟩ := select rr (by
    intro t mt
    obtain ⟨n,mn,rfl⟩ := (bc.members _ _).mp mt
    obtain ⟨w,gw,mw⟩ := predense_hit P gen gq (lab.read.pred _ mn)
    obtain ⟨my,wy⟩ := (lab.runs _ mn).2 _ mw
    exact ⟨_,(bc.mem _ _).mpr my,_,_,_,(bc.edge _ _ _).mpr (lab.read.rows.2 _ mn).2,
      (bc.edge _ _ _).mpr (ml.2 _ mn).2,(bc.mem _ _).mpr mw,(hits _ mn _ mw).mpr gw,
      (bc.edge _ _ _).mpr wy⟩)
  refine ⟨a,m,?_⟩
  intro n mn
  have nt := (bc.mem _ _).mpr mn
  obtain ⟨F,l,u,tF,tl,mu,hu,uy⟩ := e _ nt
  have ef := (map_at (bc.map lab.read.rows) tF).symm.trans (bc.app lab.read.rows mn)
  have el := (map_at (bc.map ml) tl).symm.trans (bc.app ml mn)
  subst F l
  obtain ⟨w,mw,rfl⟩ := (bc.members _ _).mp mu
  have gw := (hits _ mn _ mw).mp hu
  have gp := gen.weaker _ gq _ lab.read.root
  exact ⟨_,(map_at (bc.map (lab.runs _ mn)) uy).symm.trans (bc.app (lab.runs _ mn) mw),
    map_at (lab.read.total _ gen gp)
      ((possible_truth P gen gp).mp ⟨w,gw,lab.labels _ mn _ mw⟩)⟩

end
end IU11121.Spectra.FreshRows
