import IU11121RowsStreamTail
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

theorem stream_tail_ae (std : StandardApp V) (law : Data V V.omega Y b c g μ)
    (mv : V.mem v V.two) :
    AE V.toSets Y b μ (fun w => ∀ n, V.mem n V.omega →
      ∃ i, V.mem i V.omega ∧ ¬ V.mem i n ∧ V.app w i = v) := by
  obtain ⟨r,rd⟩ := V.relate V.omega b
    (push μ (push V.empty (push Y (push V.omega (V.env v)))))
    (fun z => V.app (z 2) (z 1) = z 3 ∧ ∀ w, V.mem w (z 4) →
      (¬ ∃ i, V.mem i (z 5) ∧ ¬ V.mem i (z 0) ∧ V.app w i = z 6) → V.mem w (z 1))
    (by solveTree11121 std)
  obtain ⟨u,mu,ev⟩ := select rd (fun n mn => misses_tail std law mv ⟨n,mn⟩)
  obtain ⟨B,ub⟩ := V.cut Y (push V.omega (V.env u))
    (fun z => ∃ n, V.mem n (z 1) ∧ V.mem (z 0) (V.app (z 2) n)) (by solveTree11121 std)
  have un : UnionSeq V.toSets u B := by
    intro y
    exact (ub _).trans (and_iff_right_of_imp fun ⟨_,mn,m⟩ => law.sub (mu.2 _ mn).1 _ m)
  obtain ⟨mb,z⟩ := null_sequence law.probability mu (fun _ m => (ev _ m).1) un
  refine ⟨B,mb,z,?_⟩
  intro w mw no n mn
  exact Classical.byContradiction fun neg => no ((un _).mpr ⟨n,mn,(ev _ mn).2 _ mw neg⟩)

theorem recurrent_ae (std : StandardApp V) (law : Data V V.omega Y b c g μ) :
    AE V.toSets Y b μ (Recurrent V) := by
  obtain ⟨A,ma,za,ea⟩ := stream_tail_ae std law ((two_iff V.laws _).mpr (.inl rfl))
  obtain ⟨B,mb,zb,eb⟩ := stream_tail_ae std law ((two_iff V.laws _).mpr (.inr rfl))
  obtain ⟨C,_,un⟩ := event_cup law.alg ma mb
  obtain ⟨mc,zc⟩ := IU11121.Spectra.null_cup law.probability ma mb za zb un
  refine ⟨C,mc,zc,fun w mw m => ⟨(law.alg.1 _).mp mw,?_⟩⟩
  intro v i mv mi
  rcases (two_iff V.laws _).mp mv with rfl|rfl
  · exact ea w mw (fun h => m ((un _).mpr (.inl h))) _ mi
  exact eb w mw (fun h => m ((un _).mpr (.inr h))) _ mi

theorem ranks_ae (std : StandardApp V) (law : Data V V.omega Y b c g μ)
    (rank : Ranks V Y b μ l) (unit : OpenUnit V (V.app μ Y) i) :
    AE V.toSets Y b μ (fun w => Recurrent V w ∧ V.mem (V.app l w) i) := by
  obtain ⟨A,ma,z,read⟩ := recurrent_ae std law
  exact ⟨A,ma,z,fun _ m h => ⟨read _ m h,(unit _).mpr (rank_inside law rank (read _ m h))⟩⟩

end
end IU11121.Spectra.FreshRows
