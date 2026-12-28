import IU13BStreamLedger
import DyaCompatible

namespace IU13B.ModelBT.Wadge.Rank.Successor
open IU16410 IU16410.ZFCModel IU11121.Forcing Line.Lz Line.Dyad
open IU13B2.Dyadic IU13B1.Large
variable {M E : ZFCModel.{0}} {P V T X p q x y i j A B α β : M.obj} {G : Set M.obj}
set_option maxHeartbeats 1600000

variable {r s k l n u v w a b c h H K Z : M.obj}

open IU16410.ZFCModel.Bank13B2 Projective
variable {D : Stock M} {f t J : M.obj} {m : M.Map f (C M) (C M)}
  {e : Inclusion M E} {R Z₁ : E.obj}

theorem long (g : Generic (second D f m) G) (hi : M.mem i M.omega) :
    ∃ s H, M.ordered s H ∈ G ∧ ∃ k, M.mem k M.omega ∧ Term M M.omega (C M) s i k := by
  obtain ⟨W,w⟩ := M.cut D.Q (push M.omega (push (C M) (M.env i)))
    (fun a => ∃ s H, a 0 = M.ordered s H ∧ ∃ k, M.mem k (a 1) ∧ Term M (a 1) (a 2) s (a 3) k)
    (by repeat first | apply dTerm | apply ZFCModel.D.some | apply ZFCModel.D.both |
          apply ZFCModel.D.atom | apply ZFCModel.D.orderedEq)
  change ∀ p, M.mem p W ↔ M.mem p D.Q ∧ ∃ s H, p = M.ordered s H ∧
    ∃ k, M.mem k M.omega ∧ Term M M.omega (C M) s i k at w
  obtain ⟨p,hp,y⟩ := g.meets (d := W) (by
    intro p h
    obtain ⟨s,H,u,rfl⟩ := split_stock D h
    obtain ⟨t,v,r,l,_,a,b⟩ := grow D m u _ (M.laws.infinity.1.2 _ hi)
    have t' := (stock_pair D _ _).mpr v
    exact ⟨_,(w _).mpr ⟨t',t,H,rfl,a.1 _ (b i ((M.mem_succ _ _).mpr (.inr rfl)))⟩,
      t',h,(edge_pair _ _ _ _ _ _ _ _).mpr r⟩)
  obtain ⟨_,s,H,rfl,t⟩ := (w _).mp y
  exact ⟨s,H,hp,t⟩

theorem committed (g : Generic (second D f m) G) (hx : real M x) :
    ∃ s H, M.ordered s H ∈ G ∧ M.mem x H := by
  obtain ⟨W,w⟩ := M.cut D.Q (M.env x)
    (fun a => ∃ s H, a 0 = M.ordered s H ∧ M.mem (a 1) H) (by int16410)
  change ∀ p, M.mem p W ↔ M.mem p D.Q ∧ ∃ s H, p = M.ordered s H ∧ M.mem x H at w
  obtain ⟨p,hp,y⟩ := g.meets (d := W) (by
    intro p h
    obtain ⟨s,H,u,rfl⟩ := split_stock D h
    obtain ⟨K,v,r,t⟩ := add_point D m u hx
    have k := (stock_pair D _ _).mpr v
    exact ⟨_,(w _).mpr ⟨k,s,K,rfl,r⟩,k,h,(edge_pair _ _ _ _ _ _ _ _).mpr t⟩)
  obtain ⟨_,s,H,rfl,t⟩ := (w _).mp y
  exact ⟨s,H,hp,t⟩

theorem jointly (g : Generic (second D f m) G) (a : M.ordered s H ∈ G) (b : M.ordered t K ∈ G) :
    ∃ u J, PairOK D u J ∧ Compare M M.omega (C M) f u J s H ∧
      Compare M M.omega (C M) f u J t K := by
  obtain ⟨p,h,l,r⟩ := g.directed _ a _ b
  obtain ⟨w,L,v,rfl⟩ := split_stock D (g.valid _ h)
  exact ⟨w,L,v,(edge_pair _ _ _ _ _ _ _ _).mp l.2.2,(edge_pair _ _ _ _ _ _ _ _).mp r.2.2⟩

end IU13B.ModelBT.Wadge.Rank.Successor
