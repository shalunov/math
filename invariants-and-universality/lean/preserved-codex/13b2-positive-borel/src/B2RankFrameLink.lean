import B2RankFrameTruth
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

theorem markedFrame.common_codes {s : SharpTruthFrame V X A} {r : SharpTruthFrame V U B}
    (p : markedFrame V s) (q : markedFrame V r) : s.C = r.C := by
  obtain ⟨P,g,m,_⟩ := p.1
  obtain ⟨Q,t,n,_⟩ := q.1
  have e := V.laws.ext P Q fun x => (g x).trans (t x).symm
  subst Q
  exact V.laws.ext _ _ fun x => (m x).trans (n x).symm

theorem upper_last {A i U : (W₁).obj}
    (l : relativeLast W₁ (sharpMarkedDefBase W₁ A) i U) :
    relativeLast V (sharpMarkedDefBase V A.val) i.val U.val := by
  obtain ⟨F,f,a⟩ := l
  exact ⟨F.val,sharp_actual_rank_marked_history h v A i F f,a⟩

theorem upper_last_eq {A i U : (W₁).obj} (o : (W₁).Ordinal i)
    (l : relativeLast W₁ (sharpMarkedDefBase W₁ A) i U)
    (m : relativeLast V (sharpMarkedDefBase V A.val) i.val Y) : U.val = Y := by
  apply relative_last_unique ((RankSets.ordinal_iff h v i).mp o) _ (upper_last h v l) m
  intro z x y a b
  obtain ⟨_,_,r⟩ := sharp_marked_def_base_exists_unique V A.val z
  exact (r x a).trans (r y b).symm

theorem boundedMarkBlock.at_frame {B γ i U O₁ C₁ E₁ S₁ : (W₁).obj} {J : V.obj}
    (p : boundedMarkBlock V κ B.val γ.val X J f) (m : V.mem i.val J)
    (u : sharpEMCutFrame W₁ ((W₁).adjoin B γ) i U O₁ C₁ E₁ S₁)
    {t : SharpTruthFrame V X (V.adjoin B.val γ.val)} (w : markedFrame V t) :
    V.sub U.val X ∧ C₁.val = t.C ∧
      ∀ c a, (W₁).mem c C₁ → (W₁).Map a (W₁).omega U →
        ((W₁).atPair S₁ c a ↔ V.atPair t.S c.val a.val) := by
  obtain ⟨Y,o,z,l⟩ := p.cut m
  have e := upper_last_eq h v u.1.1 (sharp_actual_em_order_last u.1.2) o
  subst Y
  obtain ⟨s,d,q,a,rfl,rfl,rfl⟩ := u.2
  have r : markedFrame W₁ s := ⟨⟨d,q⟩,a⟩
  obtain ⟨s',v',c,_,j⟩ := upper_frame_truth h v r
  have b : s.C.val = t.C := c.symm.trans (v'.common_codes w)
  refine ⟨z,b,?_⟩
  intro k g y t₀
  have r' : V.mem k.val s.C.val := y
  have x := l _ _ v' w k.val (c.symm ▸ r') (b ▸ r') g.val ((RankSets.map_iff h v _ _ _).mp t₀)
  rw [j] at x
  exact x

end IU13B2.Dyadic.InternalTree.Loom
