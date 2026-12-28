import IU11121RowsForecast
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

open IU11122 (obs_congr obs_const obs_and obs_or obs_not obs_all obs_some obs_imp)

variable {P₀ Q₁ : V.obj → Prop} {Q₂ Q₃ : V.obj → V.obj → Prop}

def Question (V : ZFCModel.{0}) (X I : V.obj) (P : V.obj → V.obj → Prop) :=
  ∃ r, V.Rel I X r P

theorem Question.congr (d : Question V X I Q₂)
    (e : ∀ i, V.mem i I → ∀ z, V.mem z X → (Q₂ i z ↔ Q₃ i z)) :
    Question V X I Q₃ := by
  obtain ⟨r,m,h⟩ := d
  exact ⟨r,m,fun i z mi mz => (h i z mi mz).trans (e i mi z mz)⟩

theorem Question.neg (d : Question V X I Q₂) :
    Question V X I (fun i z => ¬Q₂ i z) := by
  obtain ⟨r,_,h⟩ := d
  obtain ⟨u,m,g⟩ := V.relate I X (V.env r) (fun e => ¬V.atPair (e 2) (e 0) (e 1)) (by sets16410)
  exact ⟨u,m,fun i z mi mz => (g i z mi mz).trans (not_congr (h i z mi mz))⟩

theorem Question.event_map (d : Question V X I Q₂)
    (events : ∀ i, V.mem i I → IU11122.Observed V X b (Q₂ i)) :
    ∃ f, V.Map f I b ∧ ∀ i, V.mem i I → ∀ z, V.mem z X →
      (V.mem z (V.app f i) ↔ Q₂ i z) := by
  obtain ⟨r,_,h⟩ := d
  obtain ⟨u,g⟩ := V.relate I b (push X (V.env r)) (fun e => ∀ z, V.mem z (e 2) →
    (V.mem z (e 1) ↔ V.atPair (e 3) (e 0) z)) (by sets16410)
  obtain ⟨f,mf,fv⟩ := select g (by
    intro i mi
    obtain ⟨a,ma,ea⟩ := events i mi
    exact ⟨a,ma,fun z mz => (ea z mz).trans (h i z mi mz).symm⟩)
  exact ⟨f,mf,fun i mi z mz => (fv i mi z mz).trans (h i z mi mz)⟩

theorem Question.any (d : Question V X I Q₂) (sig : IU11121.Sigma V.toSets X b)
    (sm : V.AtMost I V.omega) (events : ∀ i, V.mem i I → IU11122.Observed V X b (Q₂ i)) :
    IU11122.Observed V X b (fun z => ∃ i, V.mem i I ∧ Q₂ i z) := by
  by_cases ne : ∃ i, V.mem i I
  · obtain ⟨r,_,h⟩ := d
    have dh : InternallyCodedRelation V (fun e i z => V.atPair (e 0) i z) :=
      fun m i z => D.atPair V (m 0) i z
    refine obs_congr (obs_some sig (onto_of_small sm ne) dh (V.env r) (fun i mi =>
      obs_congr (events i mi) (fun z mz => (h i z mi mz).symm))) ?_
    intro z mz
    exact exists_congr fun i => and_congr_right fun mi => h i z mi mz
  exact obs_congr (obs_const sig False) fun _ _ =>
    iff_of_false id (fun ⟨i,m,_⟩ => ne ⟨i,m⟩)

theorem Question.all (d : Question V X I Q₂) (sig : IU11121.Sigma V.toSets X b)
    (sm : V.AtMost I V.omega) (events : ∀ i, V.mem i I → IU11122.Observed V X b (Q₂ i)) :
    IU11122.Observed V X b (fun z => ∀ i, V.mem i I → Q₂ i z) := by
  refine obs_congr (obs_not sig (d.neg.any sig sm fun i m => obs_not sig (events i m))) ?_
  exact fun _ _ => ⟨fun no i m => Classical.byContradiction fun e => no ⟨i,m,e⟩,
    fun a ⟨i,m,h⟩ => h (a i m)⟩

end
end IU11121.Spectra.FreshRows
