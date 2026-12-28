import IU13BMoveDigits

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


include i d₀ v₀ in
theorem first_slot [Countable V.obj] (m : Mounted s₀ X Y U H) (l : Link s₀ g A₀ V₀ ρ)
    (z : Generic (internalOrder (tail_order _ (cut_order s₀.it.orderOn k) v)) Z₀) :
    let e := checkInclusion s₀.site (s₀.before g)
    let K := s₀.world g
    ∃ Y, Generic (tripleOrder A₀) Y ∧
      (∀ p, V.mem p R → e.j p ∈ Z₀ → ∀ u, V.atPair p a u → (s₀.before g).name u ∈ Y) ∧
      Pull K V₀ ρ Y = Motion.View K V₀ Z₀ := by
  intro e K
  have o := ord_mem V.laws.omegaTwo_spec.1.1 d₀
  have sub : V.sub (V.succ a) d := fun x hx =>
    ((V.mem_succ _ _).mp hx).elim (o.1 _ i _) (fun u => u.symm ▸ i)
  have c : Cut V J a Q := fun _ => ⟨fun j =>
    ⟨cut_inside s₀.left k (o.1 _ i) _ j,((s₀.left _).mp j).2⟩,fun j =>
      (s₀.left _).mpr ⟨((k _).mp j.1).1,j.2⟩⟩
  obtain ⟨B,h,eq,rfl⟩ := Tail.reverse (cut_order s₀.it.orderOn k)
    (cut_projection s₀.it o k) s₀.here c (s₀.before g) e v z
  obtain ⟨F,b',rfl⟩ := enlarge_filter s₀.it d₀ k h
  obtain ⟨Y,y,_,d',t⟩ := rebase s₀ b' m (s₀.before g)
    (eq.trans (segment_twice s₀.left k (o.1 _ i))) A₀ v₀ l
  refine ⟨_,y,?_,?_⟩
  · rintro p pr ⟨q,j,hq⟩
    obtain rfl := e.inj _ _ hq
    exact t _ ⟨j.1,pr⟩
  ext x
  constructor
  · intro u₀
    refine ⟨u₀.1,?_⟩
    rw [d'] at u₀
    obtain ⟨p,j,rfl⟩ := u₀
    exact ⟨_,⟨j.1,cut_inside s₀.right k sub _ j.2⟩,rfl⟩
  rintro ⟨i₀,p,j,rfl⟩
  obtain ⟨q,hq,eq₀⟩ := (v₀ _).mp i₀
  obtain rfl := e.inj _ _ eq₀
  rw [d']
  exact ⟨_,⟨j.1,hq.1⟩,rfl⟩

end IU13B1.BranchLift
