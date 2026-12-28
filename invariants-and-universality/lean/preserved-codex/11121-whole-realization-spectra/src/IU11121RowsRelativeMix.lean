import IU11121RowsReadyRead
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

theorem relative_frontier (P : Presentation O) (p : V.obj) (val : ∀ a, V.mem a D → O.valid a)
    (dense : ∀ a, Forcing.Refines O a p → ∃ b, Forcing.Refines O b a ∧ V.mem b D) :
    ∃ A, V.sub A D ∧ ApartConditions V P.edges A ∧
      ∀ G, Generic O G → p ∈ G → ∃ a ∈ G, V.mem a A := by
  obtain ⟨X,rx⟩ := V.cut P.carrier (push D (push P.edges (V.env p))) (fun z =>
    V.mem (z 0) (z 1) ∨ ¬ ∃ u, V.atPair (z 2) u (z 0) ∧ V.atPair (z 2) u (z 3))
    (by sets16410)
  obtain ⟨B,sub,anti,meet⟩ := dense_frontier P
    (D:=X) (fun _ m => (P.valid _).mp ((rx _).mp m).1) (by
      intro a ha
      by_cases h : ∃ u, V.atPair P.edges u a ∧ V.atPair P.edges u p
      · obtain ⟨u,ua,up⟩ := h
        obtain ⟨b,bu,mb⟩ := dense u ((P.edge _ _).mp up)
        exact ⟨b,bu.trans ((P.edge _ _).mp ua),(rx _).mpr
          ⟨(P.valid _).mpr (val _ mb),.inl mb⟩⟩
      exact ⟨a,Forcing.self ha,(rx _).mpr ⟨(P.valid _).mpr ha,.inr h⟩⟩)
  obtain ⟨A,ra⟩ := V.cut B (V.env D) (fun z => V.mem (z 0) (z 1)) (by sets16410)
  refine ⟨A,fun _ m => ((ra _).mp m).2,fun x y z mx my =>
    anti x y z ((ra _).mp mx).1 ((ra _).mp my).1,?_⟩
  intro G g pg
  obtain ⟨a,ag,ma⟩ := meet G g
  obtain ⟨u,_,ua,up⟩ := g.directed _ ag _ pg
  exact ⟨a,ag,(ra _).mpr ⟨ma,(((rx _).mp (sub _ ma)).2).resolve_right
    (fun h => h ⟨u,(P.edge _ _).mpr ua,(P.edge _ _).mpr up⟩)⟩⟩

theorem mix_below (P : Presentation O) (p : V.obj)
    {R₀ : GroundRelation V} (d₀ : InternallyCodedRelation V R₀) (σ : ℕ → V.obj)
    (dense : ∀ a, Forcing.Refines O a p → ∃ b, Forcing.Refines O b a ∧ ∃ x, R₀ σ b x) :
    ∃ n, ∀ G (g : Generic O G), p ∈ G → ∃ a ∈ G, ∃ x, R₀ σ a x ∧ g.name n = g.name x := by
  obtain ⟨D,rd⟩ := V.cut P.carrier σ
    (fun z => ∃ x, R₀ (fun j => z (j+1)) (z 0) x)
    (D.some (d₀ (fun j => j+2) 1 0))
  obtain ⟨A,sub,anti,meet⟩ := relative_frontier P p
    (D:=D) (fun _ m => (P.valid _).mp ((rd _).mp m).1) (by
      intro a ap
      obtain ⟨b,ba,x,h⟩ := dense _ ap
      exact ⟨b,ba,(rd _).mpr ⟨(P.valid _).mpr ba.1,x,h⟩⟩)
  obtain ⟨B,f,mf,ev⟩ := witness_function (A:=A) d₀ σ (fun a m => ((rd _).mp (sub _ m)).2)
  obtain ⟨n,eq⟩ := mix_names (P:=P) anti mf
  refine ⟨n,?_⟩
  intro G g pg
  obtain ⟨a,ag,ma⟩ := meet G g pg
  exact ⟨a,ag,_,ev _ ma,eq G g a ma ag⟩

end
end IU11121.Spectra.FreshRows
