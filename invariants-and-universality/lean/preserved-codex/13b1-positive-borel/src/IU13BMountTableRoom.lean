import IU13BMountStockSize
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

theorem cover2 (p : Local M P) (d : Bounds M P) (ax : M.mem A P) (bx : M.mem B P) :
    ∃ U, M.mem U P ∧ M.sub A U ∧ M.sub B U := by
  obtain ⟨U,up,r,t⟩ := d _ (p.pair ax bx)
  exact ⟨U,up,t _ (t _ r _ ((M.laws.pair_spec _ _ _).mpr (.inl rfl))),
    t _ (t _ r _ ((M.laws.pair_spec _ _ _).mpr (.inr rfl)))⟩

theorem pair_box (p : Local M P) (d : Bounds M P) (ax : M.mem A P) (bx : M.mem B P) :
    ∃ U, M.mem U P ∧ ∀ i j, M.mem i A → M.mem j B → M.atPair U i j := by
  obtain ⟨D,r,u,v⟩ := cover2 p d ax bx
  obtain ⟨U,up,q⟩ := p.square r
  exact ⟨_,up,fun i j a b => (q _).mpr ⟨_,_,u _ a,v _ b,rfl⟩⟩

theorem rows_box (p : Local M P) (d : Bounds M P) (ax : M.mem A P) :
    ∃ U, M.mem U P ∧ ∀ t n, Arity M n → M.mem t P → M.Map t n A → M.mem t U := by
  obtain ⟨V,v,q⟩ := pair_box p d p.nat ax
  obtain ⟨U,u,r⟩ := p.internal_power v
  refine ⟨U,u,?_⟩
  intro t n k tp mt
  refine (r _).mpr ⟨tp,?_⟩
  intro z h
  obtain ⟨i,a,rfl⟩ := mt.1 _ h
  have iw := k.elim (fun w => M.omega_ord.1 _ w _ a) (fun e => e ▸ a)
  exact q _ _ iw (mt.2 _ a).1

theorem truth_box (p : Local M P) (d : Bounds M P) (ax : M.mem A P) :
    ∃ U, M.mem U P ∧ ∀ n V E, M.mem n M.omega → codes M n A V →
      M.mem E P → M.sub E V → M.atPair U n E := by
  obtain ⟨W,w,k⟩ := rows_box p d ax
  obtain ⟨R,r,u⟩ := p.internal_power w
  obtain ⟨U,m,q⟩ := pair_box p d p.nat r
  refine ⟨U,m,?_⟩
  intro n V E nw c e s
  have v := p.codes_mem nw ax c
  exact q _ _ nw ((u _).mpr ⟨e,fun t l =>
    k _ _ (.inl nw) (p.trans _ v _ (s _ l)) ((c _).mp (s _ l))⟩)
end Calculus
end IU13B1.Neeman
