import IU13BOverlapGraph

namespace IU13B1.Overlap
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


variable (sys : System V P L T D φ ψ) (s₀ : Cross.Stage V P L T D Q R V.empty)
    (m₀ : Mounted s₀ X Y U H) (A₀ : Stock V)

include m₀ in
theorem encode [Countable V.obj] (c : Collapse V H₁ A U₁ f l₀)
    (M : Presentation Ω) (W ρ : V.obj) :
    ∃ μ, ∀ {G F}, ∀ g : Generic Ω G, Generic (tripleOrder A₀) F → Starts V Q R G F →
      ∀ x, V.mem x A → (g.mem (check M g (V.app f x)) (g.name μ) ↔ x ∈ Pull V W ρ F) := by
  obtain ⟨B,tr,i⟩ := ground_transitive_cover V R
  obtain ⟨_,b,m⟩ := Fragment.Read.evaluate tr Q
  have at_root {r u} (l : V.mem r R) (e : V.atPair r V.empty u) :
      V.app b u = interpret V Q u := by
    have j := (Fragment.components tr (tr _ (tr _ i _ l) _ e)).2
    rw [interpret,←(interprets _ _ _).choose_spec _ _ _ m j]
  obtain ⟨N,w⟩ := V.relate U₁ R (push V.empty (push A (push W (push f (push b (V.env ρ))))))
    (fun s => ∃ p u y, V.mem p (s 3) ∧ V.mem p (s 4) ∧ V.atPair (s 5) p (s 0) ∧
      V.atPair (s 1) (s 2) u ∧ V.atPair (s 6) u y ∧ V.atPair (s 7) p y) (by int16410)
  obtain ⟨μ,z⟩ := marked M U₁ N
  refine ⟨μ,?_⟩
  intro G F g y k x a'
  have a := c.maps.1.2 _ a'
  rw [z g]
  constructor
  · rintro ⟨j,j₀,h,r,e,t⟩
    obtain rfl := (checkInclusion M g).inj _ _ h
    obtain ⟨_,_,_,l,d⟩ := w.1 _ t
    obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) d
    obtain ⟨p,u,v,hp,hw,fp,ru,uv,pv⟩ := (w.2 _ _ j₀ l).mp t
    obtain rfl := c.injective _ _ hp a' (map_at c.maps.1 fp)
    have val := (at_root l ru).symm.trans (map_at m.map uv)
    exact ⟨hw,v,val ▸ (k _ l).mp e u ru,pv⟩
  rintro ⟨hw,v,j,pv⟩
  obtain ⟨r,u,l,ru,v'⟩ := every_slot s₀ m₀ _ (y.valid _ j)
  have ju := (Fragment.components tr (tr _ (tr _ i _ l) _ ru)).2
  have uv : V.atPair b u v := (at_root l ru).trans v' ▸ (m.map.2 _ ju).2
  exact ⟨_,a.1,rfl,r,(read_slot s₀ k l ru).mpr (v'.symm ▸ j),
    (w.2 _ _ a.1 l).mpr ⟨x,u,v,a',hw,a.2,ru,uv,pv⟩⟩

end IU13B1.Overlap
