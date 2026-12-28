import IU11121RowsSimultaneousTrials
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

variable [Countable V.obj] {gen : Generic D₀.order G₀}

variable {mk : V.mem k J}

theorem decide_over (mk : V.mem k J)
    (g : Generic (D₀.stages k).forcing G') (hp : D₀.order.valid p)
    (pu : Forcing.Prefix V.toSets p k u) (gu : u ∈ G') (A : V.obj) :
    ∃ q, Forcing.Refines D₀.order q p ∧ (∃ v ∈ G', Forcing.Prefix V.toSets q k v) ∧
      DecidesAt D₀.order (fun x => V.mem x A) q := by
  obtain ⟨P,_⟩ := D₀.read _ mk
  obtain ⟨D,hD⟩ := V.cut P.carrier (push k (push D₀.presentation.edges (push p (V.env A))))
    (fun z => ∃ q, V.atPair (z 2) q (z 3) ∧ V.mem q (z 4) ∧
      Forcing.Prefix V.toSets q (z 1) (z 0)) (by unfold Forcing.Prefix;sets16410)
  obtain ⟨r,gr,hit|miss⟩ := g.ground D
  · obtain ⟨_,q,l,m,pr⟩ := (hD _).mp hit
    exact ⟨q,(D₀.presentation.edge _ _).mp l,⟨r,gr,pr⟩,.inl m⟩
  obtain ⟨v,gv,vr,vu⟩ := g.directed _ gr _ gu
  obtain ⟨q,qp,qv⟩ := lift_initial mk hp pu vu
  refine ⟨q,qp,⟨v,gv,qv⟩,.inr ?_⟩
  intro s sq ms
  obtain ⟨w,sw⟩ := prefix_exists V s k
  have wr := (sq.2.2.2 k mk w v sw qv).1.trans vr
  exact miss w wr ((hD w).mpr ⟨(P.valid _).mpr wr.1,s,
    (D₀.presentation.edge _ _).mpr (sq.trans qp),ms,sw⟩)

omit [Countable V.obj] in
theorem generics_equal (P : Presentation O) (g : Generic O G₀) (g' : Generic O G') (ss : G₀ ⊆ G') : G₀ = G' := by
  apply Set.Subset.antisymm ss
  intro p gp
  obtain ⟨A,hA⟩ := V.cut P.carrier (push p (V.env P.edges))
    (fun z => V.atPair (z 2) (z 0) (z 1)) (by sets16410)
  obtain ⟨q,gq,m|no⟩ := g.ground A
  · obtain ⟨_,e⟩ := (hA _).mp m
    exact g.weaker q gq p ((P.edge _ _).mp e)
  obtain ⟨u,gu,uq,up⟩ := g'.directed _ (ss gq) _ gp
  exact (no u uq ((hA u).mpr ⟨(P.valid _).mpr up.1,(P.edge _ _).mpr up⟩)).elim

end
end IU11121.Spectra.FreshRows
