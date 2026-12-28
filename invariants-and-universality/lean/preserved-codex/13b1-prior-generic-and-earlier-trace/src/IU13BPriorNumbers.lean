import IU13BPriorFunction

namespace IU13B1.Prior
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


def Numbers (V : ZFCModel.{0}) (H S f x l : V.obj) :=
  (∀ v, V.mem v H → (V.mem v S ∨ V.atPair f x v) → ∃ n, V.mem n V.omega ∧ V.atPair l n v) ∧
    ∀ n u v, V.atPair l n u → V.atPair l n v → u = v

theorem number_one (k : V.Product H H K) (t : V.Product V.omega H T)
    (r : Fragment.Rule V H f) (sm : Count V S) (sub : V.sub S H) (ne : V.mem a S)
    (ix : V.mem x K) :
    ∃ l, V.mem l (V.power T) ∧ Numbers V H S f x l := by
  obtain ⟨i,j,u,v,rfl⟩ := (k _).mp ix
  obtain ⟨B,c,w⟩ := rule_fiber r u v
  let Y := V.sUnion (V.pair S B)
  have s' : Count V Y := union_bound (omegaInf V) sm c
  obtain ⟨l,m,o⟩ := onto_of_small s' ⟨a,(union_iff _ _ _ _).mpr (.inl ne)⟩
  refine ⟨l,(V.laws.power_spec _ _).mpr ?_,?_,?_⟩
  · intro z y
    obtain ⟨n,hn,rfl⟩ := m.1 _ y
    have h := (union_iff _ _ _ _).mp (m.2 _ hn).1
    exact (product_entry t _ _).mpr ⟨hn,h.elim (sub _) (fun j => ((w _).mp j).1)⟩
  · intro z m₀ h
    obtain ⟨n,hn,rfl⟩ := o z ((union_iff _ _ _ _).mpr (h.imp_right fun y => (w _).mpr ⟨m₀,y⟩))
    exact ⟨_,hn,(m.2 _ hn).2⟩
  exact fun _ _ _ a b => (map_at m a).symm.trans (map_at m b)

theorem number_all (k : V.Product H H K) (r : Fragment.Rule V H f)
    (sm : Count V S) (sub : V.sub S H) (ne : V.mem a S) :
    ∃ l T, V.Map l K T ∧ ∀ x, V.mem x K → Numbers V H S f x (V.app l x) := by
  obtain ⟨T,t⟩ := V.cartesian V.omega H
  obtain ⟨R,w⟩ := V.relate K (V.power T) (push H (push S (push f (V.env V.omega))))
    (fun s => (∀ v, V.mem v (s 2) → (V.mem v (s 3) ∨ V.atPair (s 4) (s 0) v) →
      ∃ n, V.mem n (s 5) ∧ V.atPair (s 1) n v) ∧
        ∀ n u v, V.atPair (s 1) n u → V.atPair (s 1) n v → u = v) (by int16410)
  change V.Rel K (V.power T) R (Numbers V H S f) at w
  obtain ⟨l,m,b⟩ := select w (fun _ i => number_one k t r sm sub ne i)
  exact ⟨_,_,m,b⟩

end IU13B1.Prior
