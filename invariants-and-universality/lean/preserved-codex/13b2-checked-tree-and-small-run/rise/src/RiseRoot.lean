import RiseSpanning
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3500000
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU16410.CohenRealization
namespace IU13B2.Dyadic.InternalTree.Rise
variable {V : ZFCModel.{0}} {X Y U A B C₀ H K T S a b c f g i j k χ x y z : V.obj}
variable {E F R L P N D₀ Q p q r d s t u v w n m l : V.obj}
variable {W : Stock V} {J B₀ Z : V.obj}
variable {α β γ δ ε ζ η θ ι κ μ ν ξ ο ρ σ τ φ ψ : V.obj}
open IU11121.Forcing IU11121.Extension FirstTrace StemCode
variable {O : IU11121.Forcing.Order V.toSets} {G : Set V.obj}

open SyntaxAll Fragment
variable {φ₀ ψ₀ θ₀ : Formula} {Ω o : V.obj}

open Cross IU11121.Forcing.Syntax
open Construction
variable {D' : V.obj}
variable {D D₁ J₁ β₀ β₁ B₁ p₁ p₂ q₁ q₂ b₁ b₂ x₁ x₂ y₁ y₂ : V.obj}
variable {h : V.obj}


theorem from_zero (it : Iteration V P L T D₀) (z : V.mem V.empty A)
    (step : Reaches V P L A V.empty J) : Works V P L A J := by
  intro R j p p₀ p₁
  obtain ⟨Q,l⟩ := cut_exists V P V.empty
  have u := blank_at it l
  obtain ⟨b,_,m⟩ := base_works it A Q l _ u z
  obtain rfl := null_unique it l m.1
  let F := V.singleton (V.ordered V.empty p)
  have pair (x y) : V.atPair F x y ↔ x = V.empty ∧ y = p := by
    constructor
    · intro a
      exact ordered_inj (M := V) (((V.laws.pair_spec _ _ _).mp a).elim id id)
    rintro ⟨rfl,rfl⟩
    exact (V.laws.pair_spec _ _ _).mpr (.inl rfl)
  have e := it.orderOn.refl _ (blank it)
  have f : Front V P Q L A V.empty V.empty F := by
    refine ⟨?_,?_,?_⟩
    · intro x y g
      obtain ⟨rfl,rfl⟩ := (pair _ _).mp g
      refine ⟨u,e,((j _).mp p₀).1,p₁,V.empty,?_,e⟩
      exact fun t => ⟨fun k => (V.laws.empty_spec _ k).elim,
        by rintro ⟨_,_,_,_,a⟩; exact (V.laws.empty_spec _ a).elim⟩
    · exact fun _ _ _ _ v w _ => ((pair _ _).mp v).2.trans ((pair _ _).mp w).2.symm
    intro x x₀ _
    obtain rfl := null_unique it l x₀
    exact ⟨_,_,(pair _ _).mpr ⟨rfl,rfl⟩,_,u,e,e⟩
  obtain ⟨q,q₀,_,g⟩ := step Q R l j _ _ m f
  have a := ((j _).mp q₀.1).1
  have qe := (it.order _ _ a (blank it)).mpr
    (fun _ _ i => (V.laws.empty_spec _ i).elim)
  obtain ⟨y,d,h⟩ := g _ _ ((pair _ _).mpr ⟨rfl,rfl⟩) q q₀.1 (it.orderOn.refl _ a) qe
  obtain ⟨p₂,p₃⟩ := (j _).mp p₀
  have eq := V.laws.ext y p fun x => (d x).trans (earlier_prefix it p₂ p₃ x).symm
  exact ⟨_,eq ▸ h,q₀⟩

theorem every_cut (sys : System V P L T D₀ φ₀ ψ₀) (e : Ready V P L A)
    (a : V.mem i V.omegaTwo) (b : V.mem i A) : Works V P L A i :=
  from_zero sys.iter e.1 (spanning sys e _ _ (V.laws.omegaTwo_spec.1.1.1 _ (omega_lt V) _
    V.laws.infinity.1.1) e.1 a b (fun _ x => (V.laws.empty_spec _ x).elim))

theorem master (sys : System V P L T D₀ φ₀ ψ₀) (e : Ready V P L A)
    (i : V.mem p P) (j : V.mem p A) :
    ∃ q, V.atPair L q p ∧ Reading.Master V P L A q := by
  have u := climb sys e V.laws.omegaTwo_spec.1.1 (refl _) (.inr rfl) (spanning sys e)
    (fun _ k => next_coord k) (V.laws.omegaTwo_spec.1.1.1 _ (omega_lt V) _ V.laws.infinity.1.1) e.1
  exact from_zero sys.iter e.1 u P (whole sys.iter) _ i j

end IU13B2.Dyadic.InternalTree.Rise
