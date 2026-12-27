import RealCatalogue1794

/-! A typed incidence for the original Add order. Each bit is coded by tagging its column with its truth value. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1794.Extension.Internal.Ordinary.Total
open Cardinal EastonBV EastonBV.Name
universe u
variable {V C R g a b x y z : Obj.{u}}

variable {K M Q J D E F H S T W Y Z i j p q r s t f h : Obj.{u}}

open IU1637Cohen
variable {κ : Cardinal.{u+1}} {O : Obj.{u}} {k : Add κ → Obj.{u}}
  {v : Carrier κ → Obj.{u}} {w : Carrier ℵ₀ × Bool → Obj.{u}}

structure CohenBits (V K O H : Obj.{u}) (k : Add κ → Obj.{u})
    (v : Carrier κ → Obj.{u}) (w : Carrier ℵ₀ × Bool → Obj.{u}) : Prop where
  data : H ∈ V
  colors : Enumeration K v
  columns : Enumeration O w
  entry : ∀ p i n b, tag3 (v i) (w (n,b)) (k p) ∈ H ↔ ((i,n),b) ∈ p.graph

theorem separate_bits (p : Add κ) (i j : Carrier κ) (ne : i ≠ j) :
    ∃ q ≤ p, ∃ n : Carrier ℵ₀, ((i,n),true) ∈ q.graph ∧ ((j,n),false) ∈ q.graph := by
  have fresh : ∃ n : Carrier ℵ₀, n ∉ Prod.snd '' dom p := by
    by_contra! h
    have m := (mk_le_mk_of_subset (show Set.univ ⊆ Prod.snd '' dom p from fun x _ => h x)).trans_lt
      (mk_image_le.trans_lt p.small)
    rw [mk_univ,show #(Carrier ℵ₀) = (ℵ₀ : Cardinal.{u+1}) from mk_ord_toType _] at m
    exact (lt_irrefl _ m).elim
  obtain ⟨n,hn⟩ := fresh
  have hi : (i,n) ∉ dom p := fun h => hn ⟨_,h,rfl⟩
  let q := IU1637Cohen.put le_rfl p (i,n) hi true
  have hj : (j,n) ∉ dom q := by
    intro h
    obtain ⟨b,hb⟩ := mem_dom.mp h
    rcases Set.mem_insert_iff.mp hb with e|h'
    · exact ne (Prod.mk.inj (Prod.mk.inj e).1).1.symm
    · exact hn ⟨_,mem_dom.mpr ⟨_,h'⟩,rfl⟩
  have le := put_le le_rfl q (j,n) hj false
  exact ⟨_,le.trans (put_le le_rfl p _ hi true),n,
    le_def.mp le (put_bit le_rfl p _ hi true),put_bit le_rfl q _ hj false⟩

def SplitRows (C R O H x y p : Obj.{u}) :=
  ∃ n ∈ O, tag3 x n p ∈ H ∧ ∀ q ∈ C, tag3 y n q ∈ H →
    ¬∃ r ∈ C, pairSet r p ∈ R ∧ pairSet r q ∈ R

theorem CohenBits.split (c : CohenBits V K O H k v w) (o : OrderCode C R k)
    (hx : x ∈ K) (hy : y ∈ K) (ne : ¬x.Equiv y) (hp : p ∈ C) :
    ∃ q ∈ C, SplitRows C R O H x y q ∧ pairSet q p ∈ R := by
  obtain ⟨i,ex⟩ := (c.colors.all _).mp hx
  obtain ⟨j,ey⟩ := (c.colors.all _).mp hy
  obtain ⟨a,ep⟩ := (o.carrier _).mp hp
  have nij : i ≠ j := by rintro rfl; exact ne (ex.trans ey.symm)
  obtain ⟨q,qa,n,qi,qj⟩ := separate_bits a i j nij
  refine ⟨_,o.inside q,⟨_,c.columns.inside (n,true),?_,?_⟩,
    (PSet.Mem.congr_left (pairSet_congr (.refl _) ep)).mpr ((o.order _ _).mpr qa)⟩
  · exact (PSet.Mem.congr_left (pairSet_congr (pairSet_congr ex (.refl _)) (.refl _))).mpr
      ((c.entry _ _ _ _).mpr qi)
  · rintro u hu e' ⟨r,hr,rq,ru⟩
    obtain ⟨z,ez⟩ := (o.carrier _).mp hu
    obtain ⟨b,eb⟩ := (o.carrier _).mp hr
    have h := (c.entry z j n true).mp ((PSet.Mem.congr_left
      (pairSet_congr (pairSet_congr ey (.refl _)) ez)).mp e')
    have l := (o.order b q).mp ((PSet.Mem.congr_left (pairSet_congr eb (.refl _))).mp rq)
    have m := (o.order b z).mp ((PSet.Mem.congr_left (pairSet_congr eb ez)).mp ru)
    exact Bool.false_ne_true (b.functional (le_def.mp l qj) (le_def.mp m h))

end IU1794.Extension.Internal.Ordinary.Total
end
