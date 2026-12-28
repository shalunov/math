import IU11121RowsCellReadout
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

theorem scan_domain (sm : V.AtMost C V.omega) :
    ∃ S, V.AtMost S V.omega ∧ ∀ s, V.mem s S ↔ Dom V.toSets C s := by
  obtain ⟨T,tr,m⟩ := ground_transitive_cover V C
  obtain ⟨S,cut⟩ := V.cut T (V.env C) (fun e => ∃ a, V.atPair (e 1) (e 0) a)
    (by sets16410)
  have h (s) : V.mem s S ↔ Dom V.toSets C s := by
    refine (cut _).trans ⟨fun k => k.2,?_⟩
    rintro ⟨a,ma⟩
    exact ⟨(parts_in_hull tr (tr _ m _ ma)).1,a,ma⟩
  obtain ⟨r,mr⟩ := V.relate S C (V.env C)
    (fun e => ∃ a, e 1 = V.ordered (e 0) a) (by sets16410)
  refine ⟨S,ZFCModel.trans (disjoint_codes mr ?_ ?_) sm,h⟩
  · intro s ms
    obtain ⟨a,ma⟩ := (h _).mp ms
    exact ⟨_,ma,a,rfl⟩
  rintro x y w _ _ _ ⟨a,ea⟩ ⟨d,ed⟩
  exact (ordered_inj (M:=V) (ea.symm.trans ed)).1

def ObservedDeck (V : ZFCModel.{0}) (X b C h : V.obj) :=
  V.AtMost C V.omega ∧ (∀ z, V.mem z X → V.sub (V.app h z) C) ∧
    ∀ c, V.mem c C → IU11122.Observed V X b (fun z => V.mem c (V.app h z))

theorem deck_map (std : StandardApp V) (C R T f X i : V.obj) :
    ∃ h, V.Map h X (V.power C) ∧ ∀ z, V.mem z X → Deck V C R T f z i (V.app h z) := by
  obtain ⟨r,mr⟩ := V.relate X (V.power C) (push C (push R (push T (push f (V.env i)))))
    (fun e => Deck V (e 2) (e 3) (e 4) (e 5) (e 0) (e 6) (e 1))
    (deckFD std 5 6 7 8 0 9 1)
  exact select mr (by
    intro z _
    obtain ⟨p,k⟩ := deck_exists std C R T f z i
    exact ⟨p,(V.laws.power_spec _ _).mpr (fun _ m => ((k _).mp m).1),k⟩)

theorem observed_deck (std : StandardApp V) (sig : IU11121.Sigma V.toSets X b)
    (tr : SmallTrace V I B T) (prior : ForecastBorel V X b I B f i)
    (sm : V.AtMost C V.omega) (read : ∀ z, V.mem z X → Deck V C R T f z i (V.app h z)) :
    ObservedDeck V X b C h := by
  refine ⟨sm,fun z m _ a => ((read z m _).mp a).1,?_⟩
  intro c mc
  exact obs_congr (observe_recurs std sig tr prior R c) fun _ m =>
    (and_iff_right mc).symm.trans (read _ m c).symm

theorem observe_dom (std : StandardApp V) (sig : IU11121.Sigma V.toSets X b)
    (d : ObservedDeck V X b C h) (s : V.obj) :
    IU11122.Observed V X b (fun z => Dom V.toSets (V.app h z) s) := by
  have q : Question V X C (fun a z => (∃ u, a = V.ordered s u) ∧ V.mem a (V.app h z)) :=
    V.relate C X (push s (V.env h))
      (fun e => (∃ u, e 0 = V.ordered (e 2) u) ∧ V.mem (e 0) (V.app (e 3) (e 1)))
      (by solveTree11121 std)
  refine obs_congr (q.any sig d.1 (fun a ma => obs_and sig (obs_const sig _) (d.2.2 _ ma))) ?_
  intro z m
  constructor
  · rintro ⟨_,_,⟨u,rfl⟩,k⟩
    exact ⟨u,k⟩
  rintro ⟨u,k⟩
  exact ⟨_,d.2.1 z m _ k,⟨u,rfl⟩,k⟩

macro "cellReadFDProof11121" h:term : tactic => `(tactic|
  repeat' first | exact (0 : Nat) | apply ZFCModel.D.atom | apply ZFCModel.D.equal | apply ZFCModel.D.sub | apply ZFCModel.D.atPair | apply ZFCModel.D.graph | apply ZFCModel.D.orderedEq | apply ZFCModel.D.succEq | apply tIndex | apply tEmpty | apply tOmega | apply tOne | apply tTwo | apply tApp $h | apply tOrdered | apply tSucc | apply liftatom | apply lifteq | apply liftgraph | apply liftsub | apply liftatPair | apply ZFCModel.D.both | apply ZFCModel.D.either | apply ZFCModel.D.iff | apply ZFCModel.D.neg | apply ZFCModel.D.imp | apply ZFCModel.D.some | apply ZFCModel.D.every)

theorem cellReadFD (_std : StandardApp V) (u0 u1 u2 u3 : Nat) :
    V.D (fun e => CellWalk V (e u0) (e u1) (e u2) (e u3)) := by
  unfold CellWalk CellRequires
  cellReadFDProof11121 _std

theorem cellReadFLift (std : StandardApp V) {t0 t1 t2 t3 : (Nat → V.obj) → V.obj}
    (h0 : Term V t0) (h1 : Term V t1) (h2 : Term V t2) (h3 : Term V t3) :
    V.D (fun e => CellWalk V (t0 e) (t1 e) (t2 e) (t3 e)) := by
  have z : V.D (fun e => ∃ x0, x0 = t0 e ∧ ∃ x1, x1 = t1 e ∧ ∃ x2, x2 = t2 e ∧ ∃ x3, x3 = t3 e ∧ CellWalk V x0 x1 x2 x3) := by
    apply D.some;apply D.both (h0 1 0)
    apply D.some;apply D.both (h1 2 0)
    apply D.some;apply D.both (h2 3 0)
    apply D.some;apply D.both (h3 4 0)
    exact cellReadFD std 3 2 1 0
  exact z.congr fun _ => by simp only [exists_eq_left]

theorem observe_walk (std : StandardApp V) (law : Data V J X b c g μ)
    (sm : V.AtMost J V.omega) (d : ObservedDeck V X b C h) (mt : V.Map t K J) (s : V.obj) :
    IU11122.Observed V X b (fun z => BitWalk V (V.app h z) t z s) := by
  have q : Question V X C (fun a z => V.mem a (V.app h z) → CellWalk V a t s z) :=
    V.relate C X (push h (push t (V.env s)))
      (fun e => V.mem (e 0) (V.app (e 2) (e 1)) → CellWalk V (e 0) (e 3) (e 4) (e 1))
      (by apply D.imp; · solveTree11121 std
          exact cellReadFD std 0 6 7 1)
  have sig := law.probability.1
  refine obs_congr (q.all sig d.1 ?_) (fun _ m => (bit_by_cell (d.2.1 _ m)).symm)
  intro a ma
  exact obs_congr (obs_or sig (obs_not sig (d.2.2 _ ma)) (observe_cell_walk std law sm mt a s))
    (fun _ _ => imp_iff_not_or.symm)

end
end IU11121.Spectra.FreshRows
