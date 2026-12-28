import ShuttleReader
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

theorem signs_absolute (c : constraints V n) (d : constraints V m) (e : Inclusion V E) (t : V.obj) :
    bothSigns E (e.j n) (e.j m) (e.j t) E.omega ↔ bothSigns V n m t V.omega := by
  unfold bothSigns
  rw [←e.natural,transferSub]
  refine and_congr_right fun _ => and_congr ?_ ?_
  · constructor
    · exact fun a u h => (point_absolute c h e t).mp (a _ ((e.mem _ _).mpr h))
    intro a u h
    obtain ⟨x,j,rfl⟩ := (e.members _ _).mp h
    exact (point_absolute c j e t).mpr (a x j)
  constructor
  · exact fun a u h v => a _ ((e.mem _ _).mpr h) ((point_absolute d h e t).mpr v)
  intro a u h v
  obtain ⟨x,j,rfl⟩ := (e.members _ _).mp h
  exact a x j ((point_absolute d j e t).mp v)

theorem signs_base (z : Generic (tripleOrder W) I) (h : shares W z Q₀ R₀ G e)
    (b : V.Map f (C V) D) {n m : (Ext (factor_first z)).obj}
    (p : signBank (factor_first z) A D f n m) :
    let g := factor_first z
    ∃ ι : Inclusion (Ext g) E, (∀ x, ι.j (ck g x) = e.j x) ∧
      ∃ N, ∃ w : EdgeName W N,
        let M := secondPresentation W w g
        let l := factor_second z
        let j := checkInclusion M l
        ∃ k : Inclusion (extension M l) E, (∀ x, k.j (j.j x) = ι.j x) ∧
          (∀ t, bothSigns E (ι.j n) (ι.j m) t E.omega ↔ GraphTrace V Q₀ R₀ A f G e t) ∧
          ∀ t, bothSigns (extension M l) (j.j n) (j.j m) t (extension M l).omega ↔
            GraphTrace V Q₀ R₀ A f G e (k.j t) := by
  intro g
  obtain ⟨_,⟨ι,u,_,_,N,w,k,r,_⟩,a⟩ := h
  let l := factor_second z
  let M := secondPresentation W w g
  let j := checkInclusion M l
  have link (t) : bothSigns E (ι.j n) (ι.j m) t E.omega ↔ GraphTrace V Q₀ R₀ A f G e t := by
    apply (assignment_law g b p e ι u t).trans
    exact and_congr_right fun _ => forall_congr' fun x => forall_congr' fun y =>
      imp_congr_right fun _ => imp_congr_right fun _ => imp_congr (a x y).symm Iff.rfl
  refine ⟨ι,u,N,w,k,r,link,?_⟩
  intro t
  have l₀ := signs_absolute (constraints_up p.2.2.1 j) (constraints_up p.2.2.2 j) k t
  rw [←link,←r,←r]
  exact l₀.symm

end IU13B2.Dyadic.InternalTree.Loom
