import RelayRankChallenges
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4500000
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU16410.CohenRealization
namespace IU13B2.Dyadic.InternalTree.Loom
open IU11121.Forcing IU11121.Extension FirstTrace StemCode Cross Construction Reading Rise
variable {V E : ZFCModel.{0}} {X Y U A B H K T S a b c f g i j k x y z : V.obj}
variable {F R L P N D Q p q r d s t u v w n m l π τ : V.obj}
variable {W : Stock V} {e : Inclusion V E} {G : Set V.obj}

open SyntaxAll Fragment IU11121.Forcing.Syntax
variable {φ ψ : Formula} {D₀ J Z : V.obj} {I : Set V.obj}
variable {O : IU11121.Forcing.Order V.toSets}
variable {R₀ Q₀ N₀ Y₀ U₀ S₀ : V.obj}
variable {s₀ : Cross.Stage V P L T D₀ Q₀ R₀ V.empty}
variable {B₀ F₀ C₀ : V.obj} {β : Prop}
variable {L' K' U' : V.obj}
variable {α β₀ δ ρ Ω : V.obj}
variable {η μ ν ξ γ γ' a₀ b₀ p₀ q₀ u₀ v₀ f₀ g₀ X₁ Y₁ A₁ L₁ K₁ : V.obj}
variable {H₀ : Frame V δ X Y A f L K π}
variable {F₁ : V.obj}
variable {W₀ : ZFCModel.{0}} {a₁ b₁ n₁ m₁ : V.obj}

variable {M : Presentation O} {χ : V.obj} {forms : List Formula} {r₀ : Nat → V.obj}
variable {G₀ : E.obj}
open IU11121.Forcing
open IU11121.Hull
variable {l : List Formula} {s₁ : Cross.Stage V P L T D₀ Q R a}
variable {O' : IU11121.Forcing.Order V.toSets} {M' : Presentation O'}
variable {liftTo : ∀ {B : Set V.obj}, Generic O' B → Set V.obj}
variable {goBack : ∀ {G : Set V.obj}, Generic O G → Set V.obj}

def pairedStep (V : ZFCModel.{0}) (l : List Formula) (X Y : V.obj) :=
  shields V l X Y ∧ ∀ x y z, V.mem x X → V.mem y X → z = V.ordered x y → V.mem z Y

theorem paired_coded (V : ZFCModel.{0}) (l : List Formula) : stepCoded V (pairedStep V l) := by
  intro i j
  unfold pairedStep
  apply D.both (shields_def V l i j)
  int16410

theorem paired_total (V : ZFCModel.{0}) (l : List Formula) (X : V.obj) :
    ∃ Y, bankLevel V Y ∧ pairedStep V l X Y := by
  obtain ⟨Z,w⟩ := shields_bound V l X
  obtain ⟨U,h⟩ := V.cartesian X X
  obtain ⟨B,r,m⟩ := joint_upper V Z U
  obtain ⟨Y,b,n⟩ := bank_above V B
  refine ⟨Y,b,shield_grow w (fun _ u => n _ (r _ u)),?_⟩
  rintro x y _ i j rfl
  exact n _ (m _ ((product_entry h _ _).mpr ⟨i,j⟩))

def reflectsList (V : ZFCModel.{0}) (l : List Formula) (H : V.obj) :=
  V.isTrans H ∧ Tuples V H ∧ shields V l H H

theorem reflects_pool (V : ZFCModel.{0}) (l : List Formula) (S : V.obj) :
    ∃ H, V.sub S H ∧ reflectsList V l H := by
  have c := paired_coded V l
  have u := paired_total V l
  obtain ⟨H,p⟩ := rank_pool c u S
  refine ⟨H,p.includes c,p.transitive,?_,?_⟩
  · intro x y m n
    obtain ⟨_,_,a,b,q,e⟩ := p.step c u m n
    exact e _ (q.2 _ _ _ a b rfl)
  intro φ v t m h
  obtain ⟨_,_,a,_,q,e⟩ := p.step c u m m
  exact shield_grow q.1 e _ v _ a h

def universalParts : Formula → List Formula
  | .eq _ _ | .mem _ _ | .bot => []
  | .imp p q => universalParts p ++ universalParts q
  | .all p => p :: universalParts p

theorem reflectsList.agree (h : reflectsList V l H) (φ : Formula)
    (k : ∀ ψ ∈ universalParts φ, ψ ∈ l) (s : Nat → V.obj) (d : ∀ i, V.mem (s i) H) :
    Sat V H s φ ↔ φ.holds V.mem s := by
  induction φ generalizing s with
  | eq _ _ | mem _ _ | bot => exact Iff.rfl
  | imp p q a b =>
    exact imp_congr (a (fun _ u => k _ (List.mem_append.mpr (.inl u))) _ d)
      (b (fun _ u => k _ (List.mem_append.mpr (.inr u))) _ d)
  | all p ih =>
    have w (x) (m : V.mem x H) : Sat V H (push x s) p ↔ p.holds V.mem (push x s) := by
      apply ih (fun _ b => k _ (List.mem_cons_of_mem _ b))
      rintro (_|i)
      · exact m
      exact d i
    refine ⟨?_,fun a x m => (w _ m).mpr (a x)⟩
    intro b y
    by_contra n
    obtain ⟨t,m,z⟩ := tuple h.2.1 (width p) s d
    have j : refuses V p t y := ⟨_,rfl,fun u => n ((over_tuple p (pushed z y)).mp u)⟩
    obtain ⟨x,i,r,rfl,e⟩ := h.2.2 _ (k p (List.mem_cons_self ..)) t m ⟨_,j⟩
    exact e ((over_tuple p (pushed z x)).mpr ((w _ i).mp (b x i)))

end IU13B2.Dyadic.InternalTree.Loom
