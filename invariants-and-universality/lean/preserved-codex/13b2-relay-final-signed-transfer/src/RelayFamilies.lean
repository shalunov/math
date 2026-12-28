import RelayAppend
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

theorem ambient_families (h : SetAlgebra V H) (p : allSubsets V H) (k : holdsImages V H)
    (o : V.mem V.omega H) (m : V.mem A H) : ∃ K, V.mem K H ∧ Family V A K := by
  obtain ⟨_,l⟩ := V.relate H H (V.env A)
    (fun r => nextFamily V (r 2) (r 0) (r 1)) (by unfold nextFamily; int16410)
  change V.Rel H H _ (nextFamily V A) at l
  obtain ⟨f,w,q⟩ := select l (fun _ => ambient_next h p k m)
  have e := h.trans _ o _ V.laws.infinity.1.1
  obtain ⟨b,r,i,j⟩ := V.iterate w (h.pair e e)
  obtain ⟨R,c,t⟩ := k _ _ _ o r (fun _ n => (r.2 _ n).1)
  obtain ⟨J,u⟩ := V.cut (V.sUnion R) (push V.omega (V.env b))
    (fun s => ∃ n y, V.mem n (s 1) ∧ V.atPair (s 2) n y ∧ V.mem (s 0) y) (by int16410)
  change ∀ x, V.mem x J ↔ V.mem x (V.sUnion R) ∧
    ∃ n y, V.mem n V.omega ∧ V.atPair b n y ∧ V.mem x y at u
  have put {n y x} (a : V.mem n V.omega) (d : V.atPair b n y) (v : V.mem x y) : V.mem x J :=
    (u _).mpr ⟨(V.laws.union_spec _ _).mpr ⟨_,t _ a,(map_at r d).symm ▸ v⟩,_,_,a,d,v⟩
  have init := put V.laws.infinity.1.1 i ((V.laws.pair_spec _ _ _).mpr (.inl rfl))
  have add (z x) (n : V.mem z J) (a : V.mem x A) : V.mem (V.adjoin z x) J := by
    obtain ⟨_,d,y,g,s,v⟩ := (u _).mp n
    have b₀ := (pair_domain r s).2
    exact put (V.laws.infinity.1.2 _ g) (j _ _ _ _ s (w.2 _ b₀).2 rfl)
      ((q _ b₀ _).mpr ⟨_,_,v,a,V.adjoin_iff _ _⟩)
  obtain ⟨_,v⟩ := family_exists V A
  exact ⟨_,p _ (h.join c) _ (fun _ n =>
    ((u _).mp (closed_finite init add ((v _).mp n).1 ((v _).mp n).2)).1),v⟩

def hasFiniteSets (V : ZFCModel.{0}) (H o _z : V.obj) :=
  ∀ a, V.mem a H → ∃ s, V.mem s H ∧ handShelf V H o a s

theorem ciFiniteSets : portableLaw hasFiniteSets :=
  ciAll (ciSome (ciAll (ciIff (ciMem 0 1) (ciAnd (ciSub 0 2) (ciFinite 3 0)))))

theorem PrefixView.families [Countable V.obj]
    (v : PrefixView s₁ k χ H A U f D forms l e G G₀)
    (sp : splitData V A) (b : ∀ φ ∈ fragmentList, φ ∈ l)
    (j : codeOf ciFiniteSets ∈ l) :
    ∀ X, E.mem X (readDomain e D G₀) → ∃ K, E.mem K (readDomain e D G₀) ∧ Family E X K := by
  have r := v.strengthen ciFiniteSets j (by
    intro V H h p k o A m
    obtain ⟨_,i,z⟩ := ambient_families h p k o m
    exact ⟨_,i,fun _ l => (z _).trans (and_congr Iff.rfl (ambient_finite h p o l).symm)⟩)
  have h := v.fragment sp b
  intro X m
  obtain ⟨K,n,u⟩ := r _ m
  refine ⟨_,n,?_⟩
  intro s
  have eq (i : E.mem s (readDomain e D G₀)) :=
    (u _ i).trans (and_congr Iff.rfl (inside_finite h i))
  exact ⟨fun i => (eq (h.transitive _ n _ i)).mp i,
    fun a => (eq (finite_inside h (fun _ c => h.transitive _ m _ (a.1 _ c)) a.2)).mpr a⟩

end IU13B2.Dyadic.InternalTree.Loom
