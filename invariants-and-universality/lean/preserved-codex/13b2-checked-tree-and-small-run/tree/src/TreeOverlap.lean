import TreeSpec
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3000000
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU16410.CohenRealization
namespace IU13B2.Dyadic.InternalTree
variable {V : ZFCModel.{0}} {X Y U A B C₀ H K T S a b c f g i j k χ x y z : V.obj}
variable {E F R L P N D₀ Q p q r d s t u v w n m l : V.obj}

variable {W : Stock V} {J B₀ : V.obj}
variable {α β γ δ ε ζ η θ ι κ μ ν ξ ο ρ σ τ φ ψ : V.obj}

open IU11121.Forcing IU11121.Extension SyntaxAll
namespace Construction
variable {φ₀ ψ₀ : Formula} {Ω o h M T' D' A' : V.obj}

def Common (V : ZFCModel.{0}) (a T D T' D' : V.obj) :=
  Same V a T T' ∧ Same V a D D'

theorem flip (m : Common V a T D₀ T' D') : Common V a T' D' T D₀ :=
  ⟨fun p v => (m.1 p v).symm,fun p v => (m.2 p v).symm⟩

theorem on_iff (h : ∀ x, V.mem x a → Same V x T T') :
    On V Ω o a T p ↔ On V Ω o a T' p := by
  unfold On
  refine and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ =>
    and_congr_right fun l => forall_congr' fun x => forall_congr' fun v =>
      imp_congr_right fun e => exists_congr fun r => and_congr_right fun _ => ?_
  exact h _ (l _ ⟨_,e⟩) r v

theorem below_iff (h : ∀ x, V.mem x a → Same V x D₀ D') (l : early V q a) :
    below V D₀ p q ↔ below V D' p q := by
  exact forall_congr' fun x => forall_congr' fun w => imp_congr_right fun e =>
    exists_congr fun v => and_congr_right fun _ =>
      or_congr Iff.rfl (exists_congr fun r => and_congr_right fun _ =>
        h _ (l _ ⟨_,e⟩) r (V.ordered v w))

theorem site_move (m : Site V Ω o a T D₀ P E)
    (h : ∀ x, V.mem x a → Common V x T D₀ T' D') :
    Site V Ω o a T' D' P E := by
  refine ⟨fun _ => (m.1 _).trans (on_iff (fun _ e => (h _ e).1)),m.2.1,?_⟩
  intro p q hp hq
  exact (m.2.2 _ _ hp hq).trans (below_iff (fun _ e => (h _ e).2)
    ((m.1 q).mp hq).2.2.2.1)

theorem site_equal (m : Site V Ω o a T D₀ P E) (n : Site V Ω o a T D₀ Q L) :
    P = Q ∧ E = L := by
  obtain rfl := V.laws.ext P Q fun p => (m.1 _).trans (n.1 p).symm
  refine ⟨rfl,V.laws.ext _ _ fun t => ⟨?_,?_⟩⟩
  · intro e
    obtain ⟨p,q,i,j,rfl⟩ := m.2.1 _ e
    exact (n.2.2 _ _ i j).mpr ((m.2.2 _ _ i j).mp e)
  intro e
  obtain ⟨p,q,i,j,rfl⟩ := n.2.1 _ e
  exact (m.2.2 _ _ i j).mpr ((n.2.2 _ _ i j).mp e)

theorem cell_move (m : Cell V φ₀ ψ₀ Ω o b a T D₀)
    (h : ∀ x, V.mem x a → Common V x T D₀ T' D') (k : Common V a T D₀ T' D') :
    Cell V φ₀ ψ₀ Ω o b a T' D' := by
  obtain ⟨_,_,_,_,s,p,n,r,t,d⟩ := m
  exact ⟨_,_,_,_,site_move s h,p,n,r,fun i j => (k.1 i j).symm.trans (t i j),
    fun i j => (k.2 i j).symm.trans (d i j)⟩

theorem cell_agree (m : Cell V φ₀ ψ₀ Ω o b a T D₀) (n : Cell V φ₀ ψ₀ Ω o b a T' D')
    (h : ∀ x, V.mem x a → Common V x T D₀ T' D') : Common V a T D₀ T' D' := by
  obtain ⟨_,_,_,_,s,_,l,r,t,d⟩ := m
  obtain ⟨_,_,_,_,s',_,l',r',t',d'⟩ := n
  obtain ⟨rfl,rfl⟩ := site_equal (site_move s h) s'
  obtain rfl := canonical l l'
  obtain rfl := canonical r r'
  exact ⟨fun i j => (t i j).trans (t' i j).symm,fun i j => (d i j).trans (d' i j).symm⟩
end Construction

end IU13B2.Dyadic.InternalTree
