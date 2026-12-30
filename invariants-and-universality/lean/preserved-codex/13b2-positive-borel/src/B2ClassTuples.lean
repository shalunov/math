import B2ClassFrames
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

theorem upper_later_tuple {J : V.obj} {U i n f j : (W₁).obj}
    (p : sharpEMFrameLater W₁ U (fun x => V.mem x.val J ∧ (W₁).mem x j) i n f) :
    markedTuple V J i.val n.val f.val := by
  let get (x : V.obj) (a : V.mem x n.val) : (W₁).obj := ⟨x,sharp_actual_rank_member h v n a⟩
  have s := (RankSets.map_iff h v _ _ _).mp p.1
  refine ⟨⟨s.1,?_⟩,?_,?_⟩
  · intro k t
    refine ⟨?_,(s.2 _ t).2⟩
    rw [← rank_apply h v (x := get k t) p.1 t]
    exact (p.2.1 (get k t) t).1.1
  · intro k t
    rw [← rank_apply h v (x := get k t) p.1 t]
    exact (p.2.1 (get k t) t).2
  intro k l t u m
  rw [← rank_apply h v (x := get k t) p.1 t,← rank_apply h v (x := get l u) p.1 u]
  exact p.2.2 (get k t) (get l u) t u m

def tupleClass (V : ZFCModel.{0}) (A : V.obj) (J : V.obj → Prop) :=
  ∀ j, J j → ∀ U O C E S, sharpEMCutFrame V A j U O C E S →
    ∀ i, J i → V.mem i j → ∀ n, V.mem n V.omega → ∀ z t,
      sharpEMFrameLater V U (fun x => J x ∧ V.mem x j) i n z →
      sharpEMFrameLater V U (fun x => J x ∧ V.mem x j) i n t →
      ∀ a b, V.Map a V.omega U → V.Map b V.omega U → tupleAssignment V i n z t a b →
        ∀ c, V.mem c C → (V.atPair S c a ↔ V.atPair S c b)

theorem goodMarkedSet.rank_tuples {B : (W₁).obj} {J : V.obj}
    (p : goodMarkedSet V κ B.val X J) (b : ∀ i, V.mem i J → V.sub B.val i) :
    tupleClass W₁ B (fun i => V.mem i.val J) := by
  obtain ⟨t,w⟩ := markedFrame.exists_table V X B.val
  intro j l U O C E S s i q _ n u z t' a r m g y y' e c d
  obtain ⟨sub,cc,read⟩ := p.rank_frame h v l (b _ l) s w
  have inc (f : (W₁).obj) (fm : (W₁).Map f (W₁).omega U) :
      V.Map f.val V.omega X := by
    have f' := (RankSets.map_iff h v _ _ _).mp fm
    exact ⟨f'.1,fun _ j' => ⟨sub _ (f'.2 _ j').1,(f'.2 _ j').2⟩⟩
  have ct : V.mem c.val t.C := cc ▸ (show V.mem c.val C.val from d)
  exact (read _ _ d y).trans ((p.tails _ q t w c.val ct n.val u _ _
    (upper_later_tuple h v a) (upper_later_tuple h v r) _ _ (inc m y) (inc g y')
    (e.upper h v y y' a.1 r.1)).trans (read _ _ d y').symm)

end IU13B2.Dyadic.InternalTree.Loom
