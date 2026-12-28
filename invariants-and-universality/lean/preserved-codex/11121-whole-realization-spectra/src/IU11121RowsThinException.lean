import IU11121RowsDistinctGraph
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

def CompactTest (V : ZFCModel.{0}) (Y b c μ S H : V.obj) :=
  ProductClosed V Y c H ∧ V.sub H S ∧ IU11121.Positive V.toSets b μ H

theorem thin_exception (std : StandardApp V) (law : Data V V.omega Y b c g μ)
    (size : V.AtMost Y V.omegaTwo)
    (mp : V.Map p Y Y) (sub : V.sub D Y) (pos : IU11121.Positive V.toSets b μ S)
    (no : ∀ A, V.sub A D → V.InjOn p A → ¬IU11122.NoNullHull V b μ A) :
    ∃ H K, CompactTest V Y b c μ S H ∧ V.sub K Y ∧ V.AtMost K V.omegaOne ∧
      ∀ z, V.mem z H → V.mem z D → V.mem (V.app p z) K := by
  obtain ⟨C,t⟩ := V.cut b (push Y (push b (push c (push μ (V.env S)))))
    (fun e => CompactTest V (e 1) (e 2) (e 3) (e 4) (e 5) (e 0)) (by
      unfold CompactTest ProductClosed Opens Diff Inc UnionSeq IU11121.Positive
      solveTree11121 std)
  have eq (H) : V.mem H C ↔ CompactTest V Y b c μ S H :=
    (t _).trans ⟨And.right,fun k => ⟨k.2.2.1,k⟩⟩
  obtain ⟨U,h⟩ := compact_part law pos
  have sm := ZFCModel.trans (compact_size law (A:=C) (fun _ m => ((eq _).mp m).1)) size
  by_contra fail
  have pl : Plentiful V C D p Y := by
    intro H K m s b
    by_contra n
    exact fail ⟨H,K,(eq _).mp m,s,b,fun x mx dx =>
      Classical.byContradiction fun k => n ⟨x,mx,dx,k⟩⟩
  obtain ⟨A,sa,ia,meet⟩ := distinct_graph sm ⟨U,(eq U).mpr h⟩ mp sub pl
  apply no A sa ia
  rintro ⟨E,me,zero,cover⟩
  apply pos.2
  apply split_null V.laws law.probability pos.1 me zero
  intro H mh dh
  by_contra n
  obtain ⟨Z,z,zh,pz⟩ := compact_part law (A := H) ⟨mh,n⟩
  obtain ⟨x,mx,ax⟩ := meet _ ((eq Z).mpr ⟨z,fun _ m => ((dh _).mp (zh _ m)).1,pz⟩)
  exact ((dh _).mp (zh _ mx)).2 (cover _ ax)

end
end IU11121.Spectra.FreshRows
