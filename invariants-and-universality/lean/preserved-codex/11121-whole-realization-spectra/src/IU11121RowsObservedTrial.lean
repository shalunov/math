import IU11121RowsObservedDeck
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

variable {Q₂ : V.obj → V.obj → Prop}

theorem observe_some_stem (std : StandardApp V) (sig : IU11121.Sigma V.toSets X b)
    (d : ObservedDeck V X b C h) (rel : ∀ S, Question V X S Q₂)
    (obs : ∀ s, Dom V.toSets C s → IU11122.Observed V X b (Q₂ s)) :
    IU11122.Observed V X b (fun z => ∃ s, Dom V.toSets (V.app h z) s ∧ Q₂ s z) := by
  obtain ⟨S,sm,dS⟩ := scan_domain d.1
  obtain ⟨r,_,k⟩ := rel S
  have q : Question V X S (fun s z => Dom V.toSets (V.app h z) s ∧ V.atPair r s z) :=
    V.relate S X (push h (V.env r))
      (fun e => Dom V.toSets (V.app (e 2) (e 1)) (e 0) ∧ V.atPair (e 3) (e 0) (e 1))
      (by unfold Forcing.Dom;solveTree11121 std)
  refine obs_congr (q.any sig sm ?_) ?_
  · intro s ms
    exact obs_and sig (observe_dom std sig d s)
      (obs_congr (obs s ((dS _).mp ms)) (fun z m => (k s z ms m).symm))
  intro z mz
  constructor
  · rintro ⟨s,ms,m,h⟩
    exact ⟨s,m,(k s z ms mz).mp h⟩
  rintro ⟨s,⟨t,m⟩,e⟩
  have ms := (dS s).mpr ⟨t,d.2.1 _ mz _ m⟩
  exact ⟨s,ms,⟨t,m⟩,(k s z ms mz).mpr e⟩

theorem observe_reaches (std : StandardApp V) (law : Data V J X b c g μ)
    (sm : V.AtMost J V.omega) (d : ObservedDeck V X b C h) (mt : V.Map t K J) :
    IU11122.Observed V X b (fun z => Reaches V (V.app h z) t z) := by
  have sig := law.probability.1
  have q : Question V X V.omega (fun i z => ∃ s, Dom V.toSets (V.app h z) s ∧
      Dom V.toSets s i ∧ BitWalk V (V.app h z) t z s) :=
    V.relate V.omega X (push h (V.env t)) (fun e =>
      ∃ s, Dom V.toSets (V.app (e 2) (e 1)) s ∧ Dom V.toSets s (e 0) ∧
        BitWalk V (V.app (e 2) (e 1)) (e 3) (e 1) s)
      (by
        unfold Forcing.Dom
        apply D.some;apply D.both; · solveTree11121 std
        apply D.both; · solveTree11121 std
        apply walkFLift std <;> solveTree11121 std)
  apply q.all sig (V.refl_bound _)
  intro i _
  refine observe_some_stem std sig d ?_
    (fun s _ => obs_and sig (obs_const sig _) (observe_walk std law sm d mt s))
  intro S
  exact V.relate S X (push i (push h (V.env t))) (fun e => Dom V.toSets (e 0) (e 2) ∧
    BitWalk V (V.app (e 3) (e 1)) (e 4) (e 1) (e 0)) (by
      unfold Forcing.Dom
      apply D.both; · solveTree11121 std
      apply walkFLift std <;> solveTree11121 std)

def WalkingRows (V : ZFCModel.{0}) (K J f : V.obj) :=
  ∀ n, V.mem n V.omega → V.Map (V.app f n) K J

theorem observe_pick (std : StandardApp V) (law : Data V J X b c g μ)
    (sm : V.AtMost J V.omega) (d : ObservedDeck V X b C h)
    (rows : WalkingRows V K J f) (mn : V.mem n V.omega) :
    IU11122.Observed V X b (fun z => PickTrial V (V.app h z) f z n) := by
  have sig := law.probability.1
  have q : Question V X n (fun m z => Reaches V (V.app h z) (V.app f m) z) :=
    V.relate n X (push h (V.env f)) (fun e =>
      Reaches V (V.app (e 2) (e 1)) (V.app (e 3) (e 0)) (e 1))
      (by apply reachFLift std <;> solveTree11121 std)
  exact obs_and sig (obs_const sig _) (obs_and sig (observe_reaches std law sm d (rows _ mn))
    (q.neg.all sig (sub_bound (V.omega_ord.1 _ mn))
      (fun m k => obs_not sig (observe_reaches std law sm d (rows _ (V.omega_ord.1 _ mn _ k))))))

theorem observe_digit (std : StandardApp V) (law : Data V J X b c g μ)
    (sm : V.AtMost J V.omega) (d : ObservedDeck V X b C h)
    (rows : WalkingRows V K J f) (a : V.obj) :
    IU11122.Observed V X b (fun z => ReadDigit V (V.app h z) f z a) := by
  have sig := law.probability.1
  have q : Question V X V.omega (fun n z => PickTrial V (V.app h z) f z n ∧
      ∃ s, Dom V.toSets (V.app h z) s ∧ V.mem a s ∧ BitWalk V (V.app h z) (V.app f n) z s) :=
    V.relate V.omega X (push h (push f (V.env a))) (fun e =>
      PickTrial V (V.app (e 2) (e 1)) (e 3) (e 1) (e 0) ∧
      ∃ s, Dom V.toSets (V.app (e 2) (e 1)) s ∧ V.mem (e 4) s ∧
        BitWalk V (V.app (e 2) (e 1)) (V.app (e 3) (e 0)) (e 1) s)
      (by
        unfold Forcing.Dom
        apply D.both; · apply pickFLift std <;> solveTree11121 std
        apply D.some;apply D.both; · solveTree11121 std
        apply D.both; · solveTree11121 std
        apply walkFLift std <;> solveTree11121 std)
  refine obs_congr (q.any sig (V.refl_bound _) ?_) ?_
  · intro n mn
    refine obs_and sig (observe_pick std law sm d rows mn) (observe_some_stem std sig d ?_
      (fun s _ => obs_and sig (obs_const sig _) (observe_walk std law sm d (rows _ mn) s)))
    intro S
    exact V.relate S X (push a (push h (V.env (V.app f n)))) (fun e => V.mem (e 2) (e 0) ∧
      BitWalk V (V.app (e 3) (e 1)) (e 4) (e 1) (e 0)) (by
        apply D.both; · solveTree11121 std
        apply walkFLift std <;> solveTree11121 std)
  exact fun _ _ => ⟨fun ⟨n,_,p,s,k⟩ => ⟨n,s,p,k⟩,fun ⟨n,s,p,k⟩ => ⟨n,p.1,p,s,k⟩⟩

end
end IU11121.Spectra.FreshRows
