import B2HighOrdinalRuns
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

theorem goodMarkedSet.rank_frame {B i U O₁ C₁ E₁ S₁ : (W₁).obj} {J : V.obj}
    (p : goodMarkedSet V κ B.val X J) (m : V.mem i.val J) (b : V.sub B.val i.val)
    (u : sharpEMCutFrame W₁ B i U O₁ C₁ E₁ S₁)
    {t : SharpTruthFrame V X B.val} (w : markedFrame V t) :
    V.sub U.val X ∧ C₁.val = t.C ∧
      ∀ c a, (W₁).mem c C₁ → (W₁).Map a (W₁).omega U →
        ((W₁).atPair S₁ c a ↔ V.atPair t.S c.val a.val) := by
  obtain ⟨A,Y,d,o,z,l⟩ := p.cuts _ m
  have a := V.laws.ext A B.val (fun x => (d x).trans ⟨And.left,fun j => ⟨j,b _ j⟩⟩)
  subst A
  have e := upper_last_eq h v u.1.1 (sharp_actual_em_order_last u.1.2) o
  subst Y
  obtain ⟨s,d',q,a,rfl,rfl,rfl⟩ := u.2
  have r : markedFrame W₁ s := ⟨⟨d',q⟩,a⟩
  obtain ⟨s',v',c,_,j⟩ := upper_frame_truth h v r
  have same := c.symm.trans (v'.common_codes w)
  refine ⟨z,same,?_⟩
  intro k g y t₀
  have r' : V.mem k.val s.C.val := y
  have x := l _ _ v' w k.val (c.symm ▸ r') (same ▸ r') g.val ((RankSets.map_iff h v _ _ _).mp t₀)
  rw [j] at x
  exact x

def verticalClass (V : ZFCModel.{0}) (A : V.obj) (J : V.obj → Prop) :=
  ∀ i j, J i → J j → V.mem i j → ∀ U O C E S W R D F T,
    sharpEMCutFrame V A i U O C E S → sharpEMCutFrame V A j W R D F T →
      ∀ c a, V.mem c C → V.mem a E → (V.atPair S c a ↔ V.atPair T c a)

theorem goodMarkedSet.rank_vertical {B : (W₁).obj} {J : V.obj}
    (p : goodMarkedSet V κ B.val X J) (b : ∀ i, V.mem i J → V.sub B.val i) :
    verticalClass W₁ B (fun i => V.mem i.val J) := by
  obtain ⟨t,w⟩ := markedFrame.exists_table V X B.val
  intro i j ia ja ij U O C E S W R D F T a f c g n m
  obtain ⟨_,c₁,u⟩ := p.rank_frame h v ia (b _ ia) a w
  obtain ⟨_,c₂,z⟩ := p.rank_frame h v ja (b _ ja) f w
  have e : C = D := Subtype.ext (c₁.trans c₂.symm)
  have sub := sharp_marked_last_monotone a.1.1 f.1.1 (sharp_actual_em_order_last a.1.2)
    (sharp_actual_em_order_last f.1.2) (.inr ij)
  obtain ⟨_,_,_,stock,rfl,rfl,rfl⟩ := a.2
  have l := (stock _).mp m
  have l' : (W₁).Map g (W₁).omega W :=
    ⟨l.1,fun _ o => ⟨sub _ (l.2 _ o).1,(l.2 _ o).2⟩⟩
  exact (u c g n l).trans (z c g (e ▸ n) l').symm

end IU13B2.Dyadic.InternalTree.Loom
