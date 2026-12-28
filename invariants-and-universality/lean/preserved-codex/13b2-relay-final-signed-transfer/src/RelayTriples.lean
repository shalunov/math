import RelayCouple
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

def meetsAbove (V : ZFCModel.{0}) (T L D x a : V.obj) :=
  ∃ d, V.mem d D ∧ ∃ u, V.mem u T ∧ V.atPair L d u ∧
    (∃ y, d = V.ordered a y) ∧ ∃ b, u = V.ordered b x

theorem ciLast (x u : Nat) : codesIn (fun V _ r => ∃ b, r u = V.ordered b (r x)) := by
  apply ciChange (ciSome (ciOrdered (u+1) 0 (x+1)))
  intro V H h r i
  exact ⟨fun ⟨_,_,g⟩ => ⟨_,g⟩,fun ⟨_,d⟩ => ⟨_,(ordered_inside h (i u) d).1,d⟩⟩

theorem ciMeets : codesIn (fun V _ r => meetsAbove V (r 1) (r 2) (r 3) (r 4) (r 0)) :=
  (ciBex 3 (ciBex (1+1) (ciAnd (ciEntry (2+2) 1 0) (ciAnd (ciStemAt (0+2) 1) (ciLast (4+2)
      0)))))

structure TripleDomain (V : ZFCModel.{0}) (U P Q T L : V.obj) : Prop where
  stock : V.mem T U
  order : V.mem L U
  points : ∀ z, V.mem z T ↔ coupled V P Q z
  edges : V.Rel T T L (StepBelow V V.omega (C V))
  flip : ∀ D, V.mem D U → ∃ N, V.mem N U ∧ V.Rel Q P N (fun x a => V.atPair D a x)
  tests : ∀ D x, V.mem D U → V.mem x Q → ∃ B, V.mem B U ∧
    ∀ a, V.mem a B ↔ V.mem a P ∧ meetsAbove V T L D x a

noncomputable def tripleRequests : List Formula :=
  [request (ciCoupled 1 2 0),request (ciCell (ciCoupling 3 4 1 0)),
    request (ciCell (ciEntry 3 0 1)),request ciMeets]

theorem PrefixView.tripled [Countable V.obj]
    (v : PrefixView s₁ k χ H A U f D forms l e G G₀)
    (j : ∀ φ ∈ tripleRequests, φ ∈ l)
    (o : Basis E (readDomain e D G₀)) {X p q : E.obj}
    (r : FirstTrace.Roster E (readDomain e D G₀) X p) (i : E.mem q (readDomain e D G₀)) :
    ∃ T L, TripleDomain E (readDomain e D G₀) p q T L := by
  have h := r.model
  obtain ⟨_,b,c⟩ := h.product r.order i
  obtain ⟨T,t,m⟩ := v.accept (ciCoupled 1 2 0) (j _ (by simp [tripleRequests]))
    _ b (push p (E.env q)) (in_push _ (fun _ => i) r.order)
  obtain ⟨L,d,u⟩ := cell_cut (J := fun V _ r => coupling V (r 3) (r 4) (r 1) (r 0))
    h t t (v.accept (ciCell (ciCoupling 3 4 1 0)) (j _ (by simp [tripleRequests])))
    (push E.omega (E.env X)) (in_push _ (fun _ => r.space) h.omega)
  refine ⟨_,_,t,d,?_,⟨u.1,?_⟩,?_,?_⟩
  · intro z
    refine (m _).trans (and_iff_right_of_imp ?_)
    rintro ⟨_,a,_,l,e,_⟩
    exact (c _).mpr ⟨_,_,a,l,e⟩
  · intro x y a l
    exact (u.2 _ _ a l).trans (coupling_exact ⟨o,r.points⟩
      (o.transitive _ t _ a) (o.transitive _ t _ l))
  · intro D n
    exact cell_cut (J := fun V _ r => V.atPair (r 3) (r 0) (r 1)) h i r.order
      (v.accept (ciCell (ciEntry 3 0 1)) (j _ (by simp [tripleRequests]))) (E.env D) (fun _ => n)
  intro B x n a
  exact v.accept ciMeets (j _ (by simp [tripleRequests])) _ r.order
    (push T (push L (push B (E.env x))))
    (in_push _ (in_push _ (in_push _ (fun _ => h.transitive _ i _ a) n) d) t)

end IU13B2.Dyadic.InternalTree.Loom
