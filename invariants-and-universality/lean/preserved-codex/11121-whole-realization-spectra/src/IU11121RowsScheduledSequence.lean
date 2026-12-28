import IU11121RowsScheduledNext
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

theorem scheduled_sequence [Countable V.obj] (d : MeasuredIteration V Z J) (book : ScaleBook d)
    (next : ∀ i, V.mem i J → V.mem (V.succ i) J) (hr : d.order.valid r)
    (mx : V.Map X V.omega Y) (dense : ∀ n, V.mem n V.omega →
      DenseBelow d.order r (V.app X n)) :
    ∃ f, Schedule d book r X V.omega f := by
  obtain ⟨φ,fr⟩ := UniversalCode.moveC .random 0 1 2 3 4 5
  obtain ⟨ψ,fs⟩ := UniversalCode.moveC .star 0 1 2 3 4 5
  have read (n f) (hist : History V (ScheduleRule V φ ψ) (scheduleEnv d book r X) n f) :
      Schedule d book r X n f :=
    ⟨hist.1,fun _ m _ h => (schedule_iff fr fs book).mp (hist.step m h)⟩
  obtain ⟨f,hist⟩ := dependent_history (σ:=scheduleEnv d book r X)
    (scheduleStepD V φ ψ) V.omega_ord (by
      intro n mn f h
      have sc := read _ _ h
      suffices ex : ∃ y, Scheduled d book r X n f y from
        ⟨ex.choose,(schedule_iff fr fs book).mpr ex.choose_spec⟩
      let a : Iℕ V := ⟨n,mn⟩
      rcases eq_or_lt_of_le (ProductSpace.N.nonneg a) with e|pos
      · have en : n = V.empty := congrArg Subtype.val e.symm
        subst n
        obtain ⟨_,mf⟩ := sc.1
        exact scheduled_zero book hr mf (mx.2 _ mn).2 (dense _ mn)
      obtain ⟨b,e⟩ := internal_gap (ge_one pos)
      rw [add_comm] at e
      have en : n = V.succ b.val := (congrArg Subtype.val e).trans (next_val b)
      rw [en] at sc ⊢
      have m := V.laws.infinity.1.2 _ b.num
      exact scheduled_next b.num next sc (mx.2 _ m).2 (dense _ m))
  exact ⟨f,read _ _ hist⟩

theorem Schedule.sequence (sc : Schedule D₀ book r X V.omega f) :
    ∃ g, V.Map g V.omega D₀.presentation.carrier ∧
      ∀ n, V.mem n V.omega → ∃ F h a S B, EntryData D₀ book r X f n (V.app g n) F h a S B := by
  obtain ⟨R,rr⟩ := V.relate V.omega D₀.presentation.carrier (V.env f)
    (fun z => ∃ F h a S B, V.atPair (z 2) (z 0) (stageRecord V (z 1) F h a S B))
    (by repeat' first | apply recordPairD | apply D.some)
  obtain ⟨g,mg,ev⟩ := select rr (by
    intro n mn
    obtain ⟨p,F,h,a,S,B,e⟩ := sc.entry mn
    exact ⟨p,(D₀.presentation.valid _).mpr e.root.1,F,h,a,S,B,e.entry⟩)
  refine ⟨g,mg,?_⟩
  intro n mn
  obtain ⟨F,h,a,S,B,m⟩ := ev _ mn
  exact ⟨F,h,a,S,B,sc.read m⟩

end
end IU11121.Spectra.FreshRows
