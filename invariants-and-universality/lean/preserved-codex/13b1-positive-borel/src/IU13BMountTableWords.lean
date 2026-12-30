import IU13BMountTablePredicate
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
variable {f b c d t' I' T' : M.obj}

structure Words (M : ZFCModel.{0}) (P A S : M.obj) : Prop where
  inside : M.mem S P
  table : ∃ W, M.Map S M.omega W
  exact_at : ∀ n, M.mem n M.omega → codes M n A (M.app S n)

theorem words_adm (M : ZFCModel.{0}) :
    AdmittedTest M (fun X A n U =>
      ∃ i, M.mem i X ∧ i = n ∧ ∃ a, M.mem a X ∧ a = A ∧ AllRows M X i a U) := by
  have h := ((member M 3 5).iff (mapInRank_adm M)).all 3
  have a := ((equal M 0 4).and (((equal M 1 2).and h).some 1)).some 0
  exact a

theorem words (p : Local M P) (d : Bounds M P) (ax : M.mem A P) :
    ∃ S, Words M P A S := by
  obtain ⟨U,u,q⟩ := rows_box p d ax
  obtain ⟨Z,z,k⟩ := p.internal_power u
  obtain ⟨S,sp,m,h⟩ := p.choice _ (words_adm M) _ p.nat _ z _ ax (by
    intro n nw
    obtain ⟨V,v,c⟩ := p.all_codes nw ax
    have vz := (k _).mpr ⟨v,fun i l => q _ _ (.inl nw) (p.trans _ v _ l) ((c _).mp l)⟩
    exact ⟨V,vz,n,p.trans _ p.nat _ nw,rfl,A,ax,rfl,(rows_iff p.toFiniteCore nw ax v).mpr c⟩)
  refine ⟨S,sp,⟨_,m⟩,?_⟩
  intro n nw
  obtain ⟨_,_,rfl,_,_,rfl,c⟩ := h n nw
  exact (rows_iff p.toFiniteCore nw ax (p.trans _ z _ (m.2 _ nw).1)).mp c

theorem Words.read (s : Words M P A S) (n : M.obj) (nw : M.mem n M.omega) :
    M.atPair S n (M.app S n) := by
  obtain ⟨_,m⟩ := s.table
  exact (m.2 _ nw).2

theorem Words.edge (s : Words M P A S) (p : M.atPair S n U) :
    M.mem n M.omega ∧ codes M n A U := by
  obtain ⟨_,m⟩ := s.table
  have a := (pair_domain m p).1
  exact ⟨a,map_at m p ▸ s.exact_at n a⟩
end Calculus
end IU13B1.Neeman
