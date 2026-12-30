import B2RankFrameLink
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

def cutColumn (V : ZFCModel.{0}) (A J : V.obj) :=
  ∀ i j, V.mem i J → V.mem j J → V.mem i j →
    ∀ U O C E S W R D F T,
      sharpEMCutFrame V A i U O C E S → sharpEMCutFrame V A j W R D F T →
      ∀ c a, V.mem c C → V.mem a E → (V.atPair S c a ↔ V.atPair T c a)

theorem boundedMarkBlock.vertical {B γ J : (W₁).obj}
    (p : boundedMarkBlock V κ B.val γ.val X J.val f) :
    cutColumn W₁ ((W₁).adjoin B γ) J := by
  obtain ⟨t,w⟩ := markedFrame.exists_table V X (V.adjoin B.val γ.val)
  intro i j ia ja ij U O C E S W R D F T a b c g n m
  obtain ⟨_,c₁,u⟩ := p.at_frame h v ia a w
  obtain ⟨_,c₂,z⟩ := p.at_frame h v ja b w
  have e : C = D := Subtype.ext (c₁.trans c₂.symm)
  have sub := sharp_marked_last_monotone a.1.1 b.1.1 (sharp_actual_em_order_last a.1.2)
    (sharp_actual_em_order_last b.1.2) (.inr ij)
  obtain ⟨_,_,_,stock,rfl,rfl,rfl⟩ := a.2
  have l := (stock _).mp m
  have l' : (W₁).Map g (W₁).omega W :=
    ⟨l.1,fun _ o => ⟨sub _ (l.2 _ o).1,(l.2 _ o).2⟩⟩
  exact (u c g n l).trans (z c g (e ▸ n) l').symm

theorem rank_apply {A B f x : (W₁).obj} (m : (W₁).Map f A B) (e : (W₁).mem x A) :
    ((W₁).app f x).val = V.app f.val x.val :=
  RankSets.app_val h v f x (sharp_actual_rank_member h v B
    (((RankSets.map_iff h v f A B).mp m).2 _ e).1)

theorem markedTuple.upper {J i n f : (W₁).obj} (p : markedTuple W₁ J i n f) :
    markedTuple V J.val i.val n.val f.val := by
  let get (x : V.obj) (a : V.mem x n.val) : (W₁).obj := ⟨x,sharp_actual_rank_member h v n a⟩
  refine ⟨(RankSets.map_iff h v _ _ _).mp p.1,?_,?_⟩
  · intro k t
    rw [← rank_apply h v (x := get k t) p.1 t]
    exact p.2.1 (get k t) t
  intro k l t u m
  rw [← rank_apply h v (x := get k t) p.1 t,← rank_apply h v (x := get l u) p.1 u]
  exact p.2.2 (get k t) (get l u) t u m

end IU13B2.Dyadic.InternalTree.Loom
