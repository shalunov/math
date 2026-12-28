import IU11121RowsEarlySupport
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

theorem earlier_test [Countable V.obj] {it : MeasuredIteration V Z V.omegaTwo}
    (small : SmallAntichains it.presentation)
    (good : ∀ p, V.mem p D → it.order.valid p)
    (down : ∀ p q, V.mem p D → Forcing.Refines it.order q p → V.mem q D) :
    ∃ b, V.mem b V.omegaTwo ∧ EarlierTest V it.presentation.edges D b := by
  let P := it.presentation
  obtain ⟨X,info⟩ := V.cut P.carrier (push D (V.env P.edges))
    (fun z => V.mem (z 0) (z 1) ∨ ∀ u, V.atPair (z 2) u (z 0) → ¬ V.mem u (z 1))
    (by sets16410)
  have val (x) (m : V.mem x X) := (P.valid _).mp ((info _).mp m).1
  obtain ⟨H,sub,apart,hit⟩ := dense_frontier P val (by
    intro x hx
    by_cases yes : ∃ y, V.mem y D ∧ Forcing.Refines it.order y x
    · obtain ⟨y,my,yx⟩ := yes
      exact ⟨y,yx,(info _).mpr ⟨(P.valid _).mpr yx.1,.inl my⟩⟩
    exact ⟨x,Forcing.self hx,(info _).mpr ⟨(P.valid _).mpr hx,
      .inr fun y t m => yes ⟨y,m,(P.edge _ _).mp t⟩⟩⟩)
  have sm := small _ (fun _ m => (P.valid _).mpr (val _ (sub _ m))) apart
  obtain ⟨b,mb,h⟩ := common_short (it:=it) sm (fun _ m => val _ (sub _ m))
  refine ⟨b,mb,?_⟩
  intro p mp
  obtain ⟨G,g,gp⟩ := generate it.order (good p mp)
  obtain ⟨u,gu,mu⟩ := hit G g
  obtain ⟨v,_,vp,vu⟩ := g.directed _ gp _ gu
  have k := (P.edge _ _).mpr vu
  exact ⟨u,v,((info _).mp (sub _ mu)).2.resolve_right
    (fun no => no v k (down _ _ mp vp)),h _ mu,(P.edge _ _).mpr vp,k⟩

def Assertion (V : ZFCModel.{0}) (ψ : Formula) (c e τ z x p : V.obj) :=
  ∃ a, Checked V c x a ∧ Interpret V e (push z (push a (V.env τ))) (stableSentence ψ) p

theorem assertD (V : ZFCModel.{0}) (ψ : Formula) (c e τ z x p : Nat) :
    V.D (fun s => Assertion V ψ (s c) (s e) (s τ) (s z) (s x) (s p)) := by
  unfold Assertion
  apply D.some
  refine (dChecked V (c+1) (x+1) 0).both ?_
  refine (dInterpret V (stableSentence ψ) (e+1) (p+1)
    (push (z+1) (push 0 (fun _ => τ+1)))).congr ?_
  intro s
  have eq : (fun i => s (push (z+1) (push 0 (fun _ => τ+1)) i)) =
      push (s (z+1)) (push (s 0) (V.env (s (τ+1)))) := by
    funext i
    rcases i with _|(_|i) <;> rfl
  rw [eq]

theorem assertion_iff [Countable V.obj] (P : Presentation O) (hp : O.valid p) :
    Assertion V ψ P.carrier P.edges τ z x p ↔
      ∀ G (g : Generic O G), p ∈ G →
        ψ.holds g.mem (push (g.name z) (push (check P g x) ((extension P g).env (g.name τ)))) := by
  have eq (a) (k : Checked V P.carrier x a) (G) (g : Generic O G) :
      push (g.name z) (push (check P g x) ((extension P g).env (g.name τ))) =
        g.name ∘ push z (push a (V.env τ)) := by
    rw [check_eq P g k]
    funext i
    rcases i with _|(_|i) <;> rfl
  constructor
  · rintro ⟨a,k,h⟩ G g gp
    rw [eq a k _ g]
    exact (always_iff P hp _ _).mp h _ g gp
  intro h
  obtain ⟨a,k⟩ := labels_total V P.carrier x
  refine ⟨a,k,(always_iff P hp _ _).mpr ?_⟩
  intro G g gp
  rw [← eq a k _ g]
  exact h _ g gp

theorem assertion_truth [Countable V.obj] (P : Presentation O) (g : Generic O G₀) :
    ψ.holds g.mem (push (g.name z) (push (check P g x) ((extension P g).env (g.name τ)))) ↔
      ∃ p ∈ G₀, Assertion V ψ P.carrier P.edges τ z x p := by
  refine ⟨?_,fun ⟨p,m,h⟩ => (assertion_iff P (g.valid _ m)).mp h _ g m⟩
  obtain ⟨a,k⟩ := labels_total V P.carrier x
  intro t
  have eq : push (g.name z) (push (check P g x) ((extension P g).env (g.name τ))) =
      g.name ∘ push z (push a (V.env τ)) := by
    rw [check_eq P g k]
    funext i
    rcases i with _|(_|i) <;> rfl
  rw [eq] at t
  obtain ⟨p,gp,h⟩ := (g.truth _ ψ).mp t
  refine ⟨p,gp,a,k,(always_iff P (g.valid _ gp) _ _).mpr ?_⟩
  intro G l m
  exact (l.truth _ ψ).mpr ⟨p,m,h⟩

end
end IU11121.Spectra.FreshRows
