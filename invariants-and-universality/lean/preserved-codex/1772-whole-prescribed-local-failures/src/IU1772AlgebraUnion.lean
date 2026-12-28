import IU1772AlgebraModel
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 6000000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.Algebra
open IUActualGroundForcing ZFSet Thin Spines Hulls Fusion.Uniform Ceiling Collect
variable {M N D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}
variable {d l s Z I χ κ τ μ ρ σ S : ZFSet.{u}}
variable {P : InternalForcing M} {G : Set P.Conditions}

variable {B₀ Z₀ Γ Ξ Ω Δ m h : ZFSet.{u}}

theorem sum_below (W : Space N) (idx : Indexed N n)
    (sq : Below N (prod n n) n) (dn : D ∈ n) (jn : j ∈ n) (ne : D ≠ j)
    (xm : X ∈ N) (ym : Y ∈ N) (a : Below N X n) (b : Below N Y n) :
    Below N (X ∪ Y) n := by
  obtain ⟨J,m,g⟩ := sq
  obtain ⟨F,fm,f,l⟩ := tagged W idx.1 xm m g dn a
  obtain ⟨K,km,k,r⟩ := tagged W idx.1 ym m g jn b
  have dis : SeparateKeys F K := by
    intro x y i u v
    obtain ⟨_,c⟩ := l _ _ u
    obtain ⟨_,d⟩ := r _ _ v
    exact ne (pair_inj.mp (g.2 _ _ _ c d)).1
  refine thin_relation W (W.union xm ym) idx (W.union fm km) ?_ ?_
  · intro x h
    rcases mem_union.mp h with p|p
    · obtain ⟨i,e,_⟩ := f.1.2 _ p
      exact ⟨_,(pair_mem_prod.mp (f.1.1 e)).2,mem_union.mpr (.inl e)⟩
    obtain ⟨i,e,_⟩ := k.1.2 _ p
    exact ⟨_,(pair_mem_prod.mp (k.1.1 e)).2,mem_union.mpr (.inr e)⟩
  intro x y i u v
  rcases mem_union.mp u with c|c <;> rcases mem_union.mp v with d|d
  · exact f.2 _ _ _ c d
  · exact (dis _ _ _ c d).elim
  · exact (dis _ _ _ d c).elim
  exact k.2 _ _ _ c d

structure Arithmetic (N n t : ZFSet.{u}) : Prop where
  idx : Indexed N n
  reg : Regular N n
  room : ∃ D ∈ n, ∃ i, i ∈ D
  sq : Below N (prod n n) n
  tm : t ∈ N
  rt : Regular N t
  nt : n ∈ t
  bound : ∀ i ∈ t, Below N i n

theorem Arithmetic.sum (h : Arithmetic N n t) (W : Space N)
    (xm : X ∈ N) (ym : Y ∈ N) (a : Below N X n) (b : Below N Y n) :
    Below N (X ∪ Y) n := by
  obtain ⟨D,d,i,k⟩ := h.room
  exact sum_below W h.idx h.sq d (h.reg.1.1.1 _ d _ k) (fun e => mem_irrefl _ (e ▸ k)) xm ym a b

end MixedBV.Ground.Relative.Native.Signed.Fusion.Algebra
end
