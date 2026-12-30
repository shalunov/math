import B2RankVertical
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

theorem tupleAssignment.upper {i n a b f g U J : (W₁).obj}
    (m : (W₁).Map a (W₁).omega U) (l : (W₁).Map b (W₁).omega U)
    (q : (W₁).Map f n J) (w : (W₁).Map g n J) (t : tupleAssignment W₁ i n f g a b) :
    tupleAssignment V i.val n.val f.val g.val a.val b.val := by
  intro j p
  let x : (W₁).obj := ⟨j,sharp_actual_rank_member h v (W₁).omega p⟩
  rw [← rank_apply h v (x := x) m p,← rank_apply h v (x := x) l p]
  rcases t x p with ⟨e,r⟩|⟨k,s,e,r⟩
  · exact .inl ⟨congrArg Subtype.val e,r⟩
  exact .inr ⟨k.val,s,(congrArg Subtype.val e).trans (rank_apply h v q s),
    (congrArg Subtype.val r).trans (rank_apply h v w s)⟩

def tupleColumn (V : ZFCModel.{0}) (A J : V.obj) :=
  ∀ j, V.mem j J → ∀ U O C E S, sharpEMCutFrame V A j U O C E S →
    ∀ i, V.mem i J → ∀ n, V.mem n V.omega → ∀ z t,
      markedTuple V J i n z → markedTuple V J i n t →
        ∀ a b, V.Map a V.omega U → V.Map b V.omega U → tupleAssignment V i n z t a b →
          ∀ c, V.mem c C → (V.atPair S c a ↔ V.atPair S c b)

theorem boundedMarkBlock.horizontal {B γ J : (W₁).obj}
    (p : boundedMarkBlock V κ B.val γ.val X J.val f) :
    tupleColumn W₁ ((W₁).adjoin B γ) J := by
  obtain ⟨t,w⟩ := markedFrame.exists_table V X (V.adjoin B.val γ.val)
  intro j l U O C E S s i q n u z t' a b m r y y' e c d
  obtain ⟨sub,cc,read⟩ := p.at_frame h v l s w
  have inc (g : (W₁).obj) (gm : (W₁).Map g (W₁).omega U) :
      V.Map g.val V.omega X := by
    have g' := (RankSets.map_iff h v _ _ _).mp gm
    exact ⟨g'.1,fun _ j' => ⟨sub _ (g'.2 _ j').1,(g'.2 _ j').2⟩⟩
  have ct : V.mem c.val t.C := cc ▸ (show V.mem c.val C.val from d)
  exact (read _ _ d y).trans ((p.good.tails _ q t w c.val ct n.val u _ _
    (a.upper h v) (b.upper h v) _ _ (inc m y) (inc r y')
    (e.upper h v y y' a.1 b.1)).trans (read _ _ d y').symm)

end IU13B2.Dyadic.InternalTree.Loom
