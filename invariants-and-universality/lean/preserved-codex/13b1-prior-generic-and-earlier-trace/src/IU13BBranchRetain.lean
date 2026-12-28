import IU13BBranchFrame

namespace IU13B1.BranchLift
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


open IU13B1.Motion IU13B1.Sparse IU13B2.Dyadic.InternalTree.Reading
variable (s₀ : Cross.Stage V P L T D Q R a) (g : Generic (internalOrder s₀.it.orderOn) G)
    (A₀ : Stock (s₀.world g))
variable {Y₀ S₀ T₀ B₀ t₀ F₀ w₀ c₀ b₀ ρ σ C' E'₀ J₀ p' q' V₀ n₀ : (s₀.world g).obj}
  (k : Cut V P d J) (d₀ : V.mem d V.omegaTwo) (i : V.mem a d)
  (v : Carrier (checkInclusion s₀.site (s₀.before g)) J a (segment V G Q) Y₀)
  (v₀ : Carrier (checkInclusion s₀.site (s₀.before g)) R a (segment V G Q) V₀)
variable {r₀ D₀ f₀ U₀ y₀ E₀ x₀ z₁ a₁ f₁ : (s₀.world g).obj}
  {Z₀ Z₁ : Set (s₀.world g).obj} {yes : Bool} {θ : Formula}


/-- Restrict a link in the ambient model to the two local set carriers. -/
theorem retain (V : ZFCModel.{0}) (C' Y σ : V.obj) :
    ∃ R, ∀ G, Pull V C' R G = Pull V C' σ (Motion.View V Y G) := by
  obtain ⟨R,w⟩ := V.relate C' Y (V.env σ)
    (fun e => V.atPair (e 2) (e 0) (e 1)) (by int16410)
  refine ⟨R,fun G => ?_⟩
  ext p
  constructor
  · rintro ⟨i,q,h,z⟩
    obtain ⟨_,_,_,j,e⟩ := w.1 _ z
    obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) e
    exact ⟨i,q,⟨j,h⟩,(w.2 _ _ i j).mp z⟩
  rintro ⟨i,q,⟨j,h⟩,e⟩
  exact ⟨i,q,h,(w.2 _ _ i j).mpr e⟩

include i d₀ v₀ in
theorem port [Countable V.obj] (m : Mounted s₀ X Y U H)
    (u₀ : ∀ p, (s₀.world g).mem p C' → Triple A₀ p) :
    let e := checkInclusion s₀.site (s₀.before g)
    let K := s₀.world g
    ∃ ρ, ∀ {Z}, Generic (internalOrder (tail_order e (cut_order s₀.it.orderOn k) v)) Z →
      ∃ Y, Generic (tripleOrder A₀) Y ∧ Pull K C' ρ Z = Motion.View K C' Y ∧
        (∀ p, V.mem p R → e.j p ∈ Z → ∀ u, V.atPair p a u → (s₀.before g).name u ∈ Y) ∧
        ∀ c ∈ Y, ∃ p u, V.mem p R ∧ e.j p ∈ Z ∧ V.atPair p a u ∧ (s₀.before g).name u = c := by
  intro e K
  obtain ⟨N⟩ := triple_presentation A₀
  obtain ⟨ρ,l⟩ := link_exists s₀ g A₀ v₀ N
  obtain ⟨σ,h⟩ := inverse_link s₀ g A₀ v₀ N m l
  obtain ⟨η,r⟩ := retain K C' V₀ σ
  have cp : K.sub C' N.carrier := fun _ j => (N.valid _).mpr (u₀ _ j)
  refine ⟨η,?_⟩
  intro Z z
  obtain ⟨Y,y,w,j⟩ := first_slot s₀ g A₀ k d₀ i v v₀ m l z
  have a' := h y
  rw [j] at a'
  refine ⟨_,y,(r _).trans (restrict_pull cp a'),w,?_⟩
  intro c hc
  obtain ⟨p,u,b,t,slot,name⟩ := place s₀ g A₀ m (y.valid _ hc)
  have yp := (v₀ _).mpr ⟨p,⟨b,t.2⟩,rfl⟩
  have mem : e.j p ∈ Pull K V₀ ρ Y := by
    refine ⟨yp,c,hc,(l _ yp _ (y.valid _ hc)).mpr ?_⟩
    intro v' kv
    obtain rfl := ((s₀.it.conditions _).mp t.1).1.2.1 _ _ _ kv slot
    rw [name]
    exact IU11121.Forcing.self (y.valid _ hc)
  rw [j] at mem
  exact ⟨_,_,b,mem.2,slot,name⟩

end IU13B1.BranchLift
