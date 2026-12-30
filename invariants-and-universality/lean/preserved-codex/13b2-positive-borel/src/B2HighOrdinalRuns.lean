import B2HighTail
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

theorem rank_long_blocks {J : V.obj} (r : V.sub J κ) (s : V.AtMost κ J) :
    longBlocks W₁ (fun x => V.mem x.val J) := by
  intro d k o b
  have dk := ordinal_in_actual_rank h.1.1 v (at_top _ _) ((RankSets.ordinal_iff h v d).mp o) d.property
  have kk := ordinal_in_actual_rank h.1.1 v (at_top _ _) ((RankSets.ordinal_iff h v k).mp b) k.property
  obtain ⟨I,l,t,m⟩ := large_final_part h r s kk
  obtain ⟨F,a,p⟩ := increasing_initial_part h.1 (fun _ z => r _ (l _ z)) m (h.1.1.1 _ dk)
  have go : V.Map F d.val (V.app H κ) :=
    ⟨a.1,fun _ i =>
      ⟨v.ordinals h.1.1 (at_top _ _) _ (r _ (l _ (a.2 _ i).1)),(a.2 _ i).2⟩⟩
  obtain ⟨Y,z,y⟩ := rank_image_closed h v d.property go
  have q : V.Map F d.val Y :=
    ⟨a.1,fun _ i => ⟨(y _).mpr ⟨_,i,(a.2 _ i).2⟩,(a.2 _ i).2⟩⟩
  let Y' : (W₁).obj := ⟨Y,z⟩
  let F' : (W₁).obj := ⟨F,rank_map_mem h v d.property z q⟩
  have j : (W₁).Map F' d Y' := (RankSets.map_iff h v _ _ _).mpr q
  refine ⟨F',Y',j,?_,?_⟩
  · intro i x
    change V.mem ((W₁).app F' i).val J ∧ V.mem k.val ((W₁).app F' i).val
    rw [rank_apply h v j x]
    exact ⟨l _ (a.2 _ x).1,t _ (a.2 _ x).1⟩
  intro i u x w e
  change V.mem ((W₁).app F' i).val ((W₁).app F' u).val
  rw [rank_apply h v j x,rank_apply h v j w]
  exact p _ _ x w e

def internalBlock (V : ZFCModel.{0}) (B γ J F : V.obj) :=
  orderedBlock V V.omegaOne J F ∧
    (∀ i, V.mem i J → V.Ordinal i ∧ V.mem γ i ∧ V.sub (V.adjoin B γ) i) ∧
    cutColumn V (V.adjoin B γ) J ∧ tupleColumn V (V.adjoin B γ) J

theorem omegaOneGood.internal (u : omegaOneGood V κ) (B γ : (W₁).obj)
    (o : (W₁).Ordinal γ) (b : (W₁).sub B γ) :
    ∃ J F, internalBlock W₁ B γ J F := by
  obtain ⟨X,J,F,p,_⟩ := rank_mark_block h v u B γ o b
  obtain ⟨J',F',e,_,m⟩ := p.good.inside h v p.length
  rw [←e] at p
  refine ⟨J',F',m,?_,p.vertical h v,p.horizontal h v⟩
  intro i a
  exact ⟨(RankSets.ordinal_iff h v i).mpr (ord_mem h.1.1 (p.good.ordinals _ a)),
    p.high _ a,(RankSets.sub_iff h v _ _).mpr (p.full _ a)⟩

end IU13B2.Dyadic.InternalTree.Loom
