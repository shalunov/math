import IU13BMountWitnessTable
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 8000000
open IU16410 IU16410.ZFCModel IU13B1.Large IU13B1.Large.Emb IU13B1.Large.Emb.BisimTest
open IU13B2.Dyadic.InternalTree.Loom
namespace IU13B1.Neeman
open IU13B2.Dyadic.InternalTree IU13B2.Dyadic.InternalTree.SyntaxAll
variable {M : ZFCModel.{0}} {P H X Y n V s t i j A D E F C I K g : M.obj}
variable {κ Λ ρ σ Q L Z W U B l r u w v : M.obj}
variable {S T : M.obj}
variable {G J μ p q x y a d z : M.obj}
variable {N R G₀ T₀ R₀ π α e : M.obj}

namespace Calculus
open HullCode
variable {f h b c d t' I' T' : M.obj}

open HullCode.Book

theorem action_iff (r : TruthCodes M P A B I) (p : Local M P) (ap : M.mem A P) :
    (∃ b, Action M A I C b s y) ↔ SkOp M A C M.omega s y := by
  constructor
  · rintro ⟨_,c,i,n,E,D,_,e,l,m,g,t⟩
    have nw := (r.typed _ _ _ e).2.1
    obtain ⟨V,_,v⟩ := p.all_codes nw ap
    have a := (r.complete n V E nw v).mpr ⟨c,e⟩
    exact ⟨n,V,E,i,D,nw,l,v,(v _).mpr m,fun N cl => a _ ((table_closed v v).mp cl),g,t⟩
  rintro ⟨n,V,E,i,D,nw,l,v,m,a,g,t⟩
  obtain ⟨c,e⟩ := (r.complete n V E nw v).mp (fun N cl => a _ ((table_closed v v).mpr cl))
  exact ⟨_,c,i,n,E,D,rfl,e,l,(v _).mp m,g,t⟩

theorem row_bound (cart : M.Product M.omega A W) (nw : M.mem n M.omega)
    (m : M.Map s n A) : M.mem s (M.power W) := by
  apply (M.laws.power_spec _ _).mpr
  intro z zs
  obtain ⟨j,jn,eq⟩ := m.1 _ zs
  exact (cart _).mpr ⟨j,_,M.omega_ord.1 _ nw _ jn,(m.2 _ jn).1,eq⟩

theorem Implements.stable (e : Implements M A B α F I C K)
    (r : TruthCodes M P A B I) (p : Local M P) (ap : M.mem A P)
    (u : Agreement M P A C J) (cart : M.Product M.omega A W)
    (k : M.Rel (M.power W) A R (SkOp M A C M.omega))
    (h : Holds M A (M.adjoin (M.adjoin B α) F) R U) : Stable M K U := by
  intro b s y op prev
  rcases (e _ _ _).mp op with ⟨_,_,z⟩|⟨_,_,rfl⟩|⟨_,_,rfl⟩|⟨_,rfl,sa,m⟩|t
  · exact h.1 _ ((M.adjoin_iff _ _ _).mpr (.inl ((M.adjoin_iff _ _ _).mpr (.inl z))))
  · exact h.1 _ ((M.adjoin_iff _ _ _).mpr (.inl ((M.adjoin_iff _ _ _).mpr (.inr rfl))))
  · exact h.1 _ ((M.adjoin_iff _ _ _).mpr (.inr rfl))
  · exact h.2.1 _ ⟨m.1,fun j l => ⟨prev _ _ (m.2 _ l).2,(m.2 _ l).2⟩⟩ sa
  have sk := (action_iff r p ap).mp ⟨_,t⟩
  obtain ⟨_,_,_,_,_,_,a,_,m,_,v⟩ := t
  have nw := (r.typed _ _ _ a).2.1
  obtain ⟨_,mc⟩ := u.graph
  have ya := (pair_domain mc v).2
  exact h.2.2 _ nw _ ⟨m.1,fun j l => ⟨prev _ _ (m.2 _ l).2,(m.2 _ l).2⟩⟩ _ ya
    ((k.2 _ _ (row_bound cart nw m) ya).mpr sk)
end Calculus
end IU13B1.Neeman
