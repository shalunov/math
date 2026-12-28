import IU13BHDecDistinct

namespace IU13B1.HullDecisions
open IU13B1.Hulls
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2 IU13B1.Reflection IU16410.CohenRealization
open IU13B.ModelBT IU13B.ModelBT.Wadge IU13B.ModelBT.Wadge.Projective IU16410.ZFCModel.Columns13B1
open IU13B2.Dyadic IU13B2.Dyadic.Cross IU13B2.Dyadic.InternalTree IU13B2.Dyadic.InternalTree.Rise
open IU13B2.Dyadic.InternalTree.Construction IU11121.Forcing IU11121.Extension
variable {V : ZFCModel.{0}} {X Y U A B C₀ H K S a b f j k χ x y z : V.obj}
variable {E F R L P D Q p q r d t u v n l T : V.obj}
variable {G : Set V.obj} {φ ψ : Formula}
set_option maxHeartbeats 4000000
open IU13B1.TraceName IU13B2.Dyadic.FirstTrace
variable {J I E' : V.obj} {Z : Set V.obj}
open InternalTree.SyntaxAll IU13B1.Tail IU13B.ModelBT.Wadge.Projective.Short
open IU13B1.Sparse IU13B2.Dyadic.Fragment
variable {s W N O Z₀ F₀ : V.obj} {l₀ : List Formula}
open IU13B2.Dyadic.InternalTree.Reading IU13B2.Dyadic.StemCode
variable {π τ μ ν ρ σ : V.obj} {Ω Ω' : IU11121.Forcing.Order V.toSets}
variable {M : Presentation Ω} {B₀ : Presentation Ω'} {G₀ : Set V.obj}
variable {R₁ S₁ D₁ K₁ T₁ A₁ U₁ H₁ f₁ b₁ π₁ s₁ r₁ v₁ X₁ Y₁ Z₁ : V.obj}
variable {l₁ : List Formula}
open IU13B1.Hulls IU13B1.Overlap
variable {u₀ b₀ q₀ J₀ d₀ q₁ t₀ c₀ t₁ a₀ p₀ τ₀ σ₀ ξ θ : V.obj}

open IU13B1.Supports
variable {i c m w : V.obj}

variable {o : V.obj}
variable {β : V.obj}

open IU13B1.Causal
variable {W' : ZFCModel.{0}} {T' X' Y' A' H' F' I' B' E'₀ : V.obj}
variable {V' : ZFCModel.{0}} {B'₀ : Stock V}

open IU13B1.Prior

open IU13B1.Gap

open IU13B1.PairedCuts
variable {B₁ D₀ g₁ h : V.obj}

variable (it : Iteration V P L T D₀) (cj : Cut V P j R)
    (hi : V.mem i V.omegaTwo) (hj : V.mem j V.omegaTwo)
    (sub : V.sub i j) (ci : Cut V P i Q)
    (cl : Reading.ClosedPrefixes V A)
    (nw : V.Map w V.omega A) (ont : V.Onto w V.omega A)
    (ja : V.mem j A) (de : DenseOn V P L D)

def OrderedBy (V : ZFCModel.{0}) (R L j w F D O x r : V.obj) :=
  ∃ t d, V.atPair F t d ∧ V.atPair L x t ∧
    ∃ n, V.mem n O ∧ V.atPair w n r ∧ BelowOffer V L j d D x r ∧
      ∀ m, V.mem m n → ∀ s, V.atPair w m s →
        ∀ y, V.mem y R → V.atPair L y x → ¬BelowOffer V L j d D y s

theorem dOrderedBy (V : ZFCModel.{0}) (R L j w F D O x r : Nat) :
    V.D (fun s => OrderedBy V (s R) (s L) (s j) (s w) (s F) (s D) (s O) (s x) (s r)) := by
  unfold OrderedBy BelowOffer Rise.Fits Bank13B2.Prefix
  int16410

include it cj hj cl nw ont ja de ci sub hi in
theorem next_front (prod : V.Product P P B₁) (ret : Retrieval V P L A)
    (fr : Front V P Q L A i b F) (sep : Distinguishes V P L A i F)
    (qm : Reading.Master V R L A q)
    (pr : Bank13B2.Prefix V q i b) (tr : Tracks V R L j q F) (da : V.mem D A) :
    ∃ B, V.sub B B₁ ∧ Front V P R L A j q B ∧ Carries V L F B ∧ ListedIn V D B ∧
      Distinguishes V P L A j B := by
  obtain ⟨B,v⟩ := V.relate R P (push L (push q (push R (push j (push w (push F (push D (V.env V.omega))))))))
    (fun h => V.atPair (h 2) (h 0) (h 3) ∧
      OrderedBy V (h 4) (h 2) (h 5) (h 6) (h 7) (h 8) (h 9) (h 0) (h 1))
    (by apply ZFCModel.D.both; apply ZFCModel.D.atPair; apply dOrderedBy)
  change V.Rel R P B (fun x y => V.atPair L x q ∧ Selects V R L j w F D x y) at v
  have info (x y) (m : V.atPair B x y) :
      V.mem x R ∧ V.mem y P ∧ V.atPair L x q ∧ Selects V R L j w F D x y := by
    obtain ⟨a,b',p,r,e⟩ := v.1 _ m
    obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) e
    exact ⟨p,r,(v.2 _ _ p r).mp m⟩
  have sep₁ : Distinguishes V P L A j B := by
    intro x d y r m n ne
    exact chooses_unique it cj hj sub ci cl nw ja de fr sep (info _ _ m).1 (info _ _ n).1
      (info _ _ m).2.2.2 (info _ _ n).2.2.2 ne
  have ord := cut_order it.orderOn cj
  refine ⟨B,?_,⟨?_,?_,?_⟩,?_,?_,sep₁⟩
  · intro x y
    obtain ⟨a,b',l,r,h⟩ := v.1 _ y
    exact (prod _).mpr ⟨a,b',((cj _).mp l).1,r,h⟩
  · intro x y m
    obtain ⟨a,b',d,_,_,_,_,_,_,l,h,_⟩ := info _ _ m
    exact ⟨a,d,b',(pair_domain nw l).2,h.2.2⟩
  · rintro x d y r m n ⟨z,l,k,e⟩
    by_contra ne
    have z₀ := ((cj _).mp l).1
    have x₀ := ((cj _).mp (info _ _ m).1).1
    have y₀ := ((cj _).mp (info _ _ n).1).1
    rcases sep₁ _ _ _ _ m n ne with ⟨u,p,_,_,a,g⟩|⟨u,p,_,_,a,g⟩
    · exact g ⟨_,z₀,e,it.transitive _ _ _ z₀ x₀ p k a⟩
    exact g ⟨_,z₀,k,it.transitive _ _ _ z₀ y₀ p e a⟩
  · intro x m l
    obtain ⟨t,d,y,f,ym,yx,yt,u⟩ :=
      Rise.advance it hi ci cj (ord_mem V.laws.omegaTwo_spec.1.1 hj) sub fr qm.1 pr tr m l
    obtain ⟨tm,_,dm,a,_⟩ := fr.1 _ _ f
    have yq := ord.transitive _ _ _ ym m qm.1 yx l
    obtain ⟨z,r,zm,zy,ra,e⟩ := next_label it hj cj dm de qm ret ja a da ym yq u
    obtain ⟨k,r',km,kz,h⟩ := least_offer it cj nw ont zm ra e
    have ky := ord.transitive _ _ _ km zm ym kz zy
    obtain ⟨i',n',w',h',n₀⟩ := h
    have pair := (v.2 _ _ km (de.1 _ h'.1)).mpr ⟨ord.transitive _ _ _ km ym qm.1 ky yq,
      t,d,f,ord.transitive _ _ _ km ym (cut_inside ci cj sub _ tm) ky yt,i',n',w',h',n₀⟩
    exact ⟨_,_,pair,_,km,ord.transitive _ _ _ km ym m ky yx,ord.refl _ km⟩
  · intro x y m
    obtain ⟨_,_,_,t,d,f,r,_,_,_,l,_⟩ := info _ _ m
    exact ⟨t,d,f,r,l.2.1⟩
  intro x y m
  obtain ⟨_,_,_,_,_,_,_,_,_,_,l,_⟩ := info _ _ m
  exact l.1

end IU13B1.HullDecisions
