import IU1772ResolveCombine
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 4800000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed
open IUActualGroundForcing ZFSet
variable {M D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}
variable {P : InternalForcing M}


namespace Fusion
variable {d h l s Z I B₀ : ZFSet.{u}}

theorem indexed_part (W : Space M) (hn : Indexed M n) (o : OrdinalSet n)
    (ht : t ∈ n) : Indexed M t :=
  Indexed.sub W hn (W.down hn.1 ht) (fun _ m => o.1 _ ht _ m)

theorem combine (W : Space M) (hm : I ∈ M) (ho : OrdinalSet I)
    (hn : n ∈ M) (hu : U ∈ M) (hr : R ∈ M) (hx : X ∈ M)
    (fm : f ∈ M) (gov : Governed I (prod n X) f (Allocate M n X U R))
    (ht : Indexed M t)
    (bound : ∀ i ∈ I, ∀ b g, pair i (pair b g) ∈ f → b ⊆ t) :
    Below M (collect U I R) t := by
  have data {i b g} (hi : i ∈ I) (e : pair i (pair b g) ∈ f) :
      Injects (payload U R i) b g ∧ Avoid i n X U (part i (prod n X) f) b g := by
    obtain ⟨_,_,⟨a,_,rfl,k⟩,l⟩ := split_iff.mp (gov.2 i hi _ e)
    exact ⟨k,l⟩
  have diff {i b g j c k x y z} (hi : i ∈ I) (hj : j ∈ I)
      (p : pair i (pair b g) ∈ f) (q : pair j (pair c k) ∈ f)
      (g1 : pair x z ∈ g) (k1 : pair y z ∈ k) (lt : i ∈ j) : False := by
    have l := (pair_mem_prod.mp (gov.1.1 p)).2
    obtain ⟨bn,gx⟩ := pair_mem_prod.mp l
    obtain ⟨ya,zc⟩ := pair_mem_prod.mp ((data hj q).1.1.1 k1)
    exact (data hj q).2 _ lt b bn g gx (part_pair.mpr ⟨p,lt,l⟩)
      y (payload_iff.mp ya).1 _ zc k1 (pair_mem_prod.mp ((data hi p).1.1.1 g1)).2
  refine thin_relation W (collect_mem W hu hm hr) ht
    (assembled_mem W hu hm ht.1 hn hx fm) ?_ ?_
  · intro x h
    obtain ⟨xu,i,hi,e⟩ := collect_iff.mp h
    obtain ⟨w,m,_⟩ := gov.1.2 _ hi
    obtain ⟨b,hb,g,hg,rfl⟩ := mem_prod.mp (pair_mem_prod.mp (gov.1.1 m)).2
    have inj := (data hi m).1
    obtain ⟨z,k,_⟩ := inj.1.2 x (payload_iff.mpr ⟨xu,e⟩)
    have zt := bound i hi b g m (pair_mem_prod.mp (inj.1.1 k)).2
    exact ⟨z,zt,rel_pair.mpr ⟨xu,zt,i,hi,b,hb,g,hg,m,k⟩⟩
  intro x y z u v
  obtain ⟨_,_,i,hi,b,_,g,_,p,g1⟩ := rel_pair.mp u
  obtain ⟨_,_,j,hj,c,_,k,_,q,k1⟩ := rel_pair.mp v
  rcases ho.2.2 _ hi _ hj with l|l|l
  · exact (diff hi hj p q g1 k1 l).elim
  · subst j
    obtain ⟨rfl,rfl⟩ := pair_inj.mp ((gov.1.2 _ hi).unique p q)
    exact (data hi p).1.2 _ _ _ g1 k1
  exact (diff hj hi q p k1 g1 l).elim

theorem regular_sum (W : Space M) (H : Hyp M D L)
    (hn : Indexed M n) (reg : Regular M n) (hu : Indexed M U)
    (hr : R ∈ M) (hi : I ∈ n) (sm : ∀ i ∈ I, SmallIn M n (payload U R i)) :
    SmallIn M n (collect U I R) := by
  have im := W.down hn.1 hi
  have o := reg.1.1
  obtain ⟨X,hx⟩ := W.power (W.prod hu.1 hn.1)
  obtain ⟨f,fm,g⟩ := allocate W H im (o.sub hi) (fun _ k => o.1 _ hi _ k) hn reg hu hr sm hx
  obtain ⟨k,hk,b⟩ := bound_first W hn.1 reg hi hx.1 fm g.1
  exact ⟨k,hk,o.sub hk,combine W im (o.sub hi) hn.1 hu.1 hr hx.1 fm g
    (indexed_part W hn o hk) (fun i h v w e _ l => o.2.1 _ hk _ (b i h v w e) _ l)⟩

theorem full_sum (W : Space M) (H : Hyp M D L)
    (hn : Indexed M n) (reg : Regular M n) (hu : Indexed M U)
    (hr : R ∈ M) (sm : ∀ i ∈ n, SmallIn M n (payload U R i)) :
    Below M (collect U n R) n := by
  have o := reg.1.1
  obtain ⟨X,hx⟩ := W.power (W.prod hu.1 hn.1)
  obtain ⟨f,fm,g⟩ := allocate W H hn.1 o (fun _ k => k) hn reg hu hr sm hx
  exact combine W hn.1 o hn.1 hu.1 hr hx.1 fm g hn (fun _ _ _ _ e _ l =>
    o.1 _ (pair_mem_prod.mp (pair_mem_prod.mp (g.1.1 e)).2).1 _ l)

end Fusion

end MixedBV.Ground.Relative.Native.Signed
end
