import IU13BMountCodeGraph
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 8000000
open IU16410 IU16410.ZFCModel IU13B1.Large IU13B1.Large.Emb IU13B1.Large.Emb.BisimTest
open IU13B2.Dyadic.InternalTree.Loom
namespace IU13B1.Neeman
open IU13B2.Dyadic.InternalTree IU13B2.Dyadic.InternalTree.SyntaxAll
variable {M : ZFCModel.{0}} {P H X Y n V s t i j A D E F C I K : M.obj}
variable {κ Λ ρ σ Q L Z W U B l r u v : M.obj}
variable {S T : M.obj}
variable {G J μ p q x y a d z : M.obj}
variable {N R G₀ T₀ R₀ π α e : M.obj}

namespace HullCode
variable {f h b c d t' v' w' I' : M.obj}

namespace Book
variable (w : Book M P B A K I) (g : Rules M B A K)
include w

theorem seen (e : M.atPair I c y) : ∃ D, M.mem D P ∧ Checked M B K D ∧ M.atPair D c y :=
  (w.read _ _ (w.typed _ _ e).1 (w.typed _ _ e).2).mp e

include g

theorem checked : Checked M B K I := by
  intro x y u
  obtain ⟨D,dp,a,r⟩ := w.seen u
  have step d v (p : M.atPair D d v) : M.atPair I d v := by
    obtain ⟨db,b,q,t,_,_,rfl,k,_⟩ := a _ _ p
    exact (w.read _ _ db (g.shape _ _ _ k).2.1).mpr ⟨D,dp,a,p⟩
  obtain ⟨xb,b,q,t,k,e,f,h,m⟩ := a _ _ r
  refine ⟨xb,b,q,t,k,e,f,h,?_,?_⟩
  · intro i d p
    obtain ⟨v,l,s⟩ := m.1 _ _ p
    exact ⟨v,step _ _ l,s⟩
  intro i v p
  obtain ⟨d,l,s⟩ := m.2 _ _ p
  exact ⟨d,l,step _ _ s⟩

theorem adjoin (h : FiniteCore M P) (bp : M.mem B P) (ap : M.mem A P)
    (cb : M.mem (M.ordered b q) B)
    (op : M.atPair K (M.ordered b t) y) (a : Arguments M I q t) :
    M.atPair I (M.ordered b q) y := by
  have ya := (g.shape _ _ _ op).2.1
  let z := M.ordered (M.ordered b q) y
  have zp : M.mem z P := h.ordered (h.trans _ bp _ cb) (h.trans _ ap _ ya)
  refine (w.read _ _ cb ya).mpr ⟨_,h.add _ w.inside _ zp,?_,(M.adjoin_iff _ _ _).mpr (.inr rfl)⟩
  have sub : M.sub I (M.adjoin I z) := fun _ k => (M.adjoin_iff _ _ _).mpr (.inl k)
  have lift q t (arg : Arguments M I q t) : Arguments M (M.adjoin I z) q t := by
    constructor
    · intro i d p
      obtain ⟨v,m,n⟩ := arg.1 _ _ p
      exact ⟨v,sub _ m,n⟩
    intro i v p
    obtain ⟨d,m,n⟩ := arg.2 _ _ p
    exact ⟨d,m,sub _ n⟩
  intro c x e
  rcases (M.adjoin_iff _ _ _).mp e with u|u
  · obtain ⟨d,B,Q,T,W,j,k,l,f⟩ := w.checked g _ _ u
    exact ⟨d,B,Q,T,W,j,k,l,lift _ _ f⟩
  obtain ⟨rfl,rfl⟩ := ordered_inj (M := M) u
  exact ⟨cb,b,q,t,_,rfl,rfl,op,lift _ _ a⟩
end Book
end HullCode
end IU13B1.Neeman
