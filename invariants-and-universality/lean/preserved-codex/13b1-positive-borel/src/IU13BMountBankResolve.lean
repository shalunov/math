import IU13BMountBankDemand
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
variable {G J μ p q x y a z : M.obj}
variable {N R G₀ T₀ R₀ π α e : M.obj}

open RankSets
variable {θ β f h b c A' R' W' N' p' q' : M.obj}

variable {O q₀ f₀ c₀ k k' s' H' X' Y' j' φ : M.obj}


namespace Bank
open Calculus
variable {C' D' I' K' B' W₀ h' f' g' a' b' x' y' z' Z' Y₀ : M.obj}
variable {m : Nat} {p₁ p₂ q₁ q₂ : Pred M}
variable {b₀ : Book M X Y m U V K}

open Los
theorem demand (p : Local M X) (nw : M.mem n M.omega) (hi : M.mem i n)
    (kx : M.mem κ X) (rows : ∀ t, M.mem t D → M.Map t n X)
    (res : Resolves M X κ n D i) (c : Columns M X κ n C) :
    Demand M D X (push C (push κ (M.env i))) := by
  obtain ⟨C',d,v,u⟩ := res _ c
  have ix := p.trans _ p.nat _ (M.omega_ord.1 _ nw _ hi)
  have fx := (d.family.2 _ hi).1
  refine ⟨_,fx,(tuple_iff p.trans fx kx).mpr (d.functions _ hi),?_⟩
  rintro k xk ik ⟨t,_,td,off⟩
  obtain ⟨s,ms,rs⟩ := point c p.trans (p.rows _ nw _ c.family) ik
  obtain ⟨w,mw,rw⟩ := point d p.trans (p.rows _ nw _ d.family) ik
  have wx := p.rows _ nw _ mw
  have wi := mw.2 _ hi
  have h := u _ ik _ _ ms mw rs rw ⟨_,td,(off_column p c nw xk ik ms rs (rows _ td)).mp off⟩
  exact ⟨_,wx,⟨h,(off_column p c nw xk ik ms rs mw).mpr (row_varies c d v ik ms mw rs rw)⟩,
    _,wi.1,(graphIn_iff p.trans wx ix wi.1).mpr wi.2,
    (graphIn_iff p.trans fx xk wi.1).mpr (rw _ _ _ (d.family.2 _ hi).2 wi.2)⟩

theorem resolve_demand (p : Local M X) (nw : M.mem n M.omega) (hi : M.mem i n)
    (kx : M.mem κ X) (rows : ∀ t, M.mem t D → M.Map t n X)
    (c : Columns M X κ n C) (r : Demand M D X (push C (push κ (M.env i)))) :
    ∃ C', Columns M X κ n C' ∧ Varies M n C C' i ∧
      ∀ k, M.mem k κ → ∀ t u, M.Map t n X → M.Map u n X →
        RowAt M C k t → RowAt M C' k u →
        (∃ v, M.mem v D ∧ column M n X t v i) → M.mem u D := by
  obtain ⟨f,fx,fm,g⟩ := r
  have m := (tuple_iff p.trans fx kx).mp fm
  have ix := p.trans _ p.nat _ (M.omega_ord.1 _ nw _ hi)
  have cx := p.rows _ nw _ c.family
  apply Los.resolve c hi fx m
  rintro k ik ⟨y,_,t,td,mt,_,off⟩
  have xk := p.trans _ kx _ ik
  have tx := p.rows _ nw _ mt
  obtain ⟨z,zx,⟨zd,v⟩,b,bx,j,h⟩ :=
    g _ xk ik ⟨_,tx,td,(off_iff p.trans cx xk tx).mpr off⟩
  rw [map_at m ((graphIn_iff p.trans fx xk bx).mp h)]
  exact ⟨_,zd,rows _ zd,(graphIn_iff p.trans zx ix bx).mp j,(off_iff p.trans cx xk zx).mp v⟩

end Bank
end IU13B1.Neeman
