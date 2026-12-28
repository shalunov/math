import IU11121RowsQueryTrap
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

variable {L₀ L₁ Y₀ Y₁ : V.obj}

variable {mi : V.mem i J} {Q₀ : Presentation (D₀.stages i).forcing}

variable {R₀ : ∀ M : ZFCModel.{0}, M.obj → M.obj → M.obj → M.obj → Prop}

variable {R₁ : ∀ M : ZFCModel.{0}, M.obj → M.obj → M.obj → M.obj → M.obj → Prop}

variable {G' : Set V.obj} {U₃ X₃ Y₃ F₃ : W.obj}

variable {gen : Generic D₀.order G₀}

variable {mk : V.mem k J}

open IU11121 (Ratio PosRat RatLT Inc FiniteSubset Cylinder Generated Diff UnionSeq)

variable {it : MeasuredIteration V Z V.omegaTwo}

open IU11121 (Meas Pre ProdSet Probability UnionOf)

variable {Z' b' c' g' μ' O₁ a' : W.obj}

variable {book' : ScaleBook it} {gi : Generic it.order G₀}

variable {D' Y' F' y' r' S' : W.obj}

theorem MatchesTape.extend_bits (hit : MatchesTape V p T s w) (mp : V.Map p T A)
    (nd : Node V.toSets κ N s k) (cut : TapeCut V κ N K k)
    (bc : BaseChange V W ι) (mw : V.Map w J V.two) (mx : W.Map x₁ (ι J) W.two)
    (kj : V.sub K J) (eq : SameBits W (ι K) (ι w) x₁) :
    MatchesTape W (ι p) (ι T) (ι s) x₁ := by
  obtain ⟨_,ms⟩ := nd.2.1
  have mw' := bc.bits mw
  have mt := (bc.tape mp).mpr hit
  intro t i n g P y a b c sy j z yz d
  have e := mt _ _ _ _ _ _ a b c sy j z yz d
  obtain ⟨l,u,su,rfl,rfl⟩ := bc.pair_down ms sy
  have ml := (pair_domain ms su).1
  have mu := nd.2.2 _ ml
  rw [map_at ms su] at mu
  obtain ⟨v,q,uv,rfl,rfl⟩ := bc.pair_down mu yz
  have m := cut _ _ ml (pair_domain mu uv).1
  rw [← bc.ordered] at e ⊢
  have r := (eq _ ((bc.mem _ _).mpr m)).symm.trans (map_at mw' e)
  exact r ▸ (mx.2 _ ((bc.mem _ _).mpr (kj _ m))).2

theorem Adherent.runs_forward (std : StandardApp V) (bc : BaseChange V W ι)
    (sc : Scale V.toSets Φ N) (tr : InternalTree.Tree V.toSets κ Φ N p T r)
    (sq : V.Product V.omega V.omega J)
    (live : ∀ w, V.mem w S → V.Map w J V.two ∧ LiveTape V κ N p T w)
    (near : Adherent W (ι J) (ι S) x₁) (mx : W.Map x₁ (ι J) W.two) :
    RunsForever W (ι p) (ι T) x₁ := by
  obtain ⟨k,nd⟩ := labelled tr tr.2.1
  obtain ⟨_,mp⟩ := tr.1
  let m : Iℕ V := ⟨k,nd.1⟩
  intro u mu
  obtain ⟨i,mi,rfl⟩ := bc.naturals mu
  let n : Iℕ V := ⟨i,mi⟩
  let l := m + (n+1)
  have le : m ≤ l := le_add_of_nonneg_right (ProductSpace.N.nonneg _)
  have il : n < l := step_le.mp (le_add_of_nonneg_left (ProductSpace.N.nonneg _))
  obtain ⟨K,fk,_,cut⟩ := tape_cut sc sq κ l (finite_zero V J)
  obtain ⟨x,mx',eq⟩ := near (ι K) ⟨(bc.sub _ _).mpr fk.1,bc.finite fk.2⟩
  obtain ⟨w,mw,rfl⟩ := (bc.members _ _).mp mx'
  obtain ⟨wm,lv⟩ := live w mw
  obtain ⟨s,ms,ns,hit⟩ := lv.reaches std tr (α:=m) (β:=l) nd le
  obtain ⟨_,sm⟩ := ns.2.1
  exact ⟨_,_,(bc.mem _ _).mpr ms,(bc.edge _ _ _).mpr (sm.2 _ (ProductSpace.N.lt.mp il)).2,
    hit.extend_bits mp ns cut bc wm mx fk.1 eq⟩

end
end IU11121.Spectra.FreshRows
