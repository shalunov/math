import RelayDomains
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

theorem ciPart : codesIn (fun V _ r => ∃ n, V.mem n (r 1) ∧
    ∃ p, V.mem p (r 2) ∧ V.atPair (r 3) n p ∧ V.mem (r 0) p) :=
  (ciBex 1 (ciBex (2+1) (ciAnd (ciEntry (3+2) 1 0) (ciMem (0+2) 0))))

theorem union_ops (h : FirstTrace.Fragment V H) (j : numberedRows V H V.omega V.empty)
    (z : canCut V H (fun V _ r => ∃ n, V.mem n (r 1) ∧
      ∃ p, V.mem p (r 2) ∧ V.atPair (r 3) n p ∧ V.mem (r 0) p)) :
    UnionOps V H := by
  intro P f p t m
  constructor
  · intro a r
    obtain ⟨B,b,k⟩ := z _ (h.join p) (push V.omega (push P (V.env f)))
      (in_push _ (in_push _ (fun _ => t) p) h.omega)
    have l : a = B := by
      apply V.laws.ext
      intro x
      rw [r,k]
      constructor
      · rintro ⟨n,d,i⟩
        exact ⟨(V.laws.union_spec _ _).mpr ⟨_,(m.2 _ d).1,i⟩,n,d,_,(m.2 _ d).1,(m.2 _ d).2,i⟩
      rintro ⟨_,n,d,w,_,s,i⟩
      exact ⟨n,d,(map_at m s).symm ▸ i⟩
    exact l.symm ▸ b
  intro X A x l q g
  have c (n y) (d : V.mem n V.omega) : onRow V P f n y ↔ Has V (V.app f n) y := by
    constructor
    · rintro ⟨_,_,k,y⟩
      rw [map_at m k]
      exact y
    exact fun y => ⟨_,(m.2 _ d).1,(m.2 _ d).2,y⟩
  obtain ⟨B,u,w,i⟩ := j _ p _ t _ x (by
    intro n d
    obtain ⟨_,a,e⟩ := g _ d
    exact ⟨_,a.1,a.2,fun _ _ y => (e _).mpr ((c _ _ d).mp y)⟩)
  have eq : A = B := by
    apply V.laws.ext
    intro y
    constructor
    · intro a
      have b := l _ a
      obtain ⟨n,d,k⟩ := (q _).mp a
      exact (i _ (h.transitive _ x _ b)).mpr ⟨b,n,d,(c _ _ d).mpr k⟩
    intro a
    obtain ⟨_,n,d,k⟩ := (i _ (h.transitive _ u _ a)).mp a
    exact (q _).mpr ⟨n,d,(c _ _ d).mp k⟩
  subst A
  exact ⟨u,w⟩

noncomputable def countRequests : List Formula :=
  [codeOf ciNumbered,codeOf ciNumberedRows,request ciPart]

theorem PrefixView.count_ops [Countable V.obj]
    (v : PrefixView s₁ k χ H A U f D forms l e G G₀)
    (sp : splitData V A) (b : ∀ φ ∈ fragmentList, φ ∈ l)
    (m : ∀ φ ∈ countRequests, φ ∈ l) :
    CountOps E (readDomain e D G₀) ∧ UnionOps E (readDomain e D G₀) := by
  have h := v.fragment sp b
  refine ⟨numbered_ops h (v.strengthen ciNumbered (m _ (by simp [countRequests]))
    (fun _ _ => ambient_numbered)),union_ops h ?_ (v.accept ciPart (m _ (by simp [countRequests])))⟩
  exact v.strengthen ciNumberedRows (m _ (by simp [countRequests])) (fun _ _ => ambient_numbered_rows)

end IU13B2.Dyadic.InternalTree.Loom
