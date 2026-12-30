import B2SameExtension
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 13000000
open IU16410 IU16410.ZFCModel IU11121.Forcing IU11121.Extension IU13B2.Dyadic.Cross
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {O : IU11121.Forcing.Order V.toSets} {S : Set V.obj}
variable {B x y a b c u v k X Y T f α β γ τ ρ ξ : V.obj}
variable {M : Presentation O} {g : Generic O S}
variable {s t : Nat → V.obj}
open IU16410.ZFCModel.Bank13B2 StemCode Rise
variable {π A U D H L R Q K Z P F N W : V.obj}


open IU13B1.Large
variable {κ : V.obj}
variable (h : Inaccessible V κ) (v : levels V κ H)
local notation "W₁" => rankModel h v

theorem goodMarkedSet.inside {J : V.obj} (p : goodMarkedSet V κ B X J)
    (q : orderedBlock V V.omegaOne J f) :
    ∃ J' f' : (W₁).obj, J'.val = J ∧ f'.val = f ∧ orderedBlock W₁ (W₁).omegaOne J' f' := by
  have g := v.ordinals h.1.1 (at_top _ _)
  have o := g _ h.one
  have m : V.Map f V.omegaOne (V.app H κ) :=
    ⟨q.1.1,fun _ b => ⟨g _ (p.ordinals _ (q.1.2 _ b).1),(q.1.2 _ b).2⟩⟩
  obtain ⟨Y,l,t⟩ := rank_image_closed h v o m
  have e : Y = J := by
    apply V.laws.ext
    intro x
    rw [t]
    exact ⟨fun ⟨_,_,u⟩ => (pair_domain q.1 u).2,fun a => by
      obtain ⟨i,b,rfl⟩ := q.2.1 x a
      exact ⟨i,b,(q.1.2 _ b).2⟩⟩
  subst Y
  let J' : (W₁).obj := ⟨J,l⟩
  let f' : (W₁).obj := ⟨f,rank_map_mem h v o l q.1⟩
  have k : (W₁).Map f' (W₁).omegaOne J' := (RankSets.map_iff h v _ _ _).mpr q.1
  refine ⟨J',f',rfl,rfl,k,?_,?_⟩
  · intro x a
    obtain ⟨i,b,c⟩ := q.2.1 x.val a
    exact ⟨⟨i,sharp_actual_rank_member h v (W₁).omegaOne b⟩,b,
      Subtype.ext ((RankSets.app_val h v _ _ (sharp_actual_rank_member h v J' (q.1.2 _ b).1)).trans c)⟩
  intro i j a b u
  change V.mem ((W₁).app f' i).val ((W₁).app f' j).val
  have val (x : (W₁).obj) (t : (W₁).mem x (W₁).omegaOne) : ((W₁).app f' x).val = V.app f x.val :=
    RankSets.app_val h v f' x (sharp_actual_rank_member h v J' (q.1.2 _ t).1)
  rw [val _ a,val _ b]
  exact q.2.2 _ _ a b u

end IU13B2.Dyadic.InternalTree.Loom
