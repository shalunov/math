import TreePredense
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3000000
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU16410.CohenRealization
namespace IU13B2.Dyadic.InternalTree
variable {V : ZFCModel.{0}} {X Y U A B C₀ H K T S a b c f g i j k χ x y z : V.obj}
variable {E F R L P N D₀ Q p q r d s t u v w n m l : V.obj}

variable {W : Stock V} {J B₀ : V.obj}
variable {α β γ δ ε ζ η θ ι κ μ ν ξ ο ρ σ τ φ ψ : V.obj}

open IU11121.Forcing IU11121.Extension Cross StemCode
namespace Reading
variable {O : IU11121.Forcing.Order V.toSets} {G : Set V.obj}
variable {π τ ρ₀ δ₀ γ₀ : V.obj}

def LocalSupply (M : ZFCModel.{0}) (A : Stock M) :=
  ∀ (τ S : M.obj) (forms : List Formula) (params : List M.obj), Count M S →
    ∃ (Z : Presentation (tripleOrder A)) (B : M.obj), Preparation Z τ S B forms ∧
      (∀ x ∈ params, M.mem x B) ∧
      ∀ p, M.mem p B → Triple A p →
        ∃ q, Refines (tripleOrder A) q p ∧ Master M Z.carrier Z.edges B q

theorem supply (W : Stock V) : LocalSupply V W := by
  intro τ S l params c
  obtain ⟨Z⟩ := triple_presentation W
  obtain ⟨A,d,s⟩ := pre_read Z τ l params c
  obtain ⟨_,_,_,_,_,_,h⟩ := d.read
  refine ⟨Z,A,d,s,?_⟩
  intro p i t
  obtain ⟨q,k,w,_⟩ := h _ i t
  exact ⟨q,k,master_direct Z w⟩

/-- The ground system and both names are fixed before any generic.
The local hull is constructed in the prefix world. -/
theorem iterated_supplies (V : ZFCModel.{0}) :
    ∃ P L T D φ ψ, Construction.System V P L T D φ ψ ∧
      ∀ a, V.mem a V.omegaTwo → ∃ Q R, Cut V P a Q ∧ Cut V P (V.succ a) R ∧
      ∃ (s : Cross.Stage V P L T D Q R a) (N E X Y : V.obj), Construction.Mounted s N E X Y ∧
        ∀ {G} (g : Generic (internalOrder s.it.orderOn) G),
          ∃ A : Stock (s.world g), LocalSupply (s.world g) A ∧
            ∃ z : Generic (tripleOrder A) (s.active g A),
              Generic (successor A (factor_first z)) (secondFilter z) ∧
              joint A (factor_first z) (secondFilter z) = s.active g A := by
  obtain ⟨P,L,T,D,φ,ψ,m,h⟩ := Construction.installed V
  refine ⟨_,_,_,_,_,_,m,?_⟩
  intro a u
  obtain ⟨_,_,c,d,s,_,_,_,_,w⟩ := h _ u
  refine ⟨_,_,c,d,s,_,_,_,_,w,?_⟩
  intro G g
  obtain ⟨A⟩ := stock_exists (s.world g)
  obtain ⟨_,_,_,_,_,z,_,i,j⟩ := w.evaluated g A
  exact ⟨A,supply A,z,i,j⟩

variable {Z : V.obj} {l : List Formula}

theorem Setup.master_test {M : Presentation O} (w : Setup M H A U f a b π τ d r v X Y Z l)
    (s : Master V M.carrier M.edges A q) (g : Generic O G) (h : q ∈ G) :
    Pass V π d r X Y (Stream V b G) ∧
      ∀ i, V.mem i V.omega →
        ((extension M g).mem (IU11121.Extension.check M g i) (g.name τ) ↔ Scan V π v (Stream V b G) i) := by
  have t := master_hits M s g h
  exact ⟨(true_test w.read w.masks w.old w.tests g).mpr t,w.read.digit g ((w.read.test G).mpr t)⟩
end Reading

end IU13B2.Dyadic.InternalTree
