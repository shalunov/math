import CardinalSquare

/-! A successor of any infinite initial is regular. Singular targets have unboundedly many ground initials. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 4500000
noncomputable section
universe u
namespace ClosedSites.Shared
open IUActualGroundForcing ZFSet MixedBV.Ground MixedBV.Ground.Relative ClosedSites.Model
open scoped Classical
variable {M D L V S T E J a b i j k r x y z f g X Y n t I U F R : ZFSet.{u}} {δ : Ordinal.{u}}
open MixedBV.Ground.Relative.Native MixedBV.Ground.Relative.Native.Signed
open MixedBV.Ground.Relative.Native.Signed.Fusion
open Ordinal Order
local notation "Ω" => ord ω
variable {α β : Ordinal.{u}}


theorem next_regular (W : Space M) (H : Hyp M D L) (ht : t ∈ M)
    (inf : Relative.Infinite M n) (nt : Next M n t) : Regular M t := by
  have o := nt.2.1.1
  have hm := W.down ht nt.1
  have nx := initial_index W hm inf
  have inc : Ω ⊆ t := fun _ h => o.1 _ nt.1 _ (contains_omega inf.1.1 inf.2 h)
  have it : Relative.Infinite M t := ⟨nt.2.1,infinite_of_contains o inc⟩
  have tx := initial_index W ht it
  have lim := infinite_limit W ht it
  refine ⟨nt.2.1,o,W.diagonal ht,?_⟩
  rintro I hI ⟨f,fm,fn,cof⟩
  have ix := indexed_part W tx o hI
  let R := pairSep (fun j x => ∃ z ∈ t, pair j z ∈ f ∧ x ∈ z) I t
  have v := two ht fm
  have rm : R ∈ M := relation W ix.1 ht v _
    (Test.someIn W (parameter v 0).up.up
      ((Test.edge W Slot.new.up.up Slot.new (parameter v 1).up.up.up).and
        (Test.mem Slot.new.up Slot.new)))
  have sm (j) (hj : j ∈ I) : Below M (payload t R j) n := by
    obtain ⟨z,e,u⟩ := fn.2 _ hj
    have zt := (pair_mem_prod.mp (fn.1 e)).2
    refine restrict_below W (payload_mem' W ht rm (W.down ix.1 hj)) (W.down ht zt) hm ?_
      (previous W ht nt zt)
    intro x hx
    obtain ⟨_,_,a,_,ja,xa⟩ := rel_pair.mp (payload_iff.mp hx).2
    exact u a ja ▸ xa
  have union := join_family W H ix nx tx rm sm
  have sub : t ⊆ collect t I R := by
    intro x hx
    obtain ⟨y,hy,xy⟩ := lim.2 _ hx
    obtain ⟨j,ji,z,zt,jz,yz⟩ := cof y hy
    have xz := yz.elim (fun e => e ▸ xy) (fun k => o.2.1 _ zt _ k _ xy)
    exact collect_iff.mpr ⟨hx,j,ji,rel_pair.mpr ⟨ji,hx,z,zt,jz,xz⟩⟩
  have u := restrict_below W ht (collect_mem W ht ix.1 rm) (W.prod ix.1 hm) sub union
  have p := times W ix.1 hm hm hm (previous W ht nt hI) (identity_below W hm (fun _ e => e))
  exact nt.2.1.2 n nt.1 (compose_injections W ht (W.prod hm hm) hm
    (compose_injections W ht (W.prod ix.1 hm) (W.prod hm hm) u p)
    (infinite_square W H hm inf))

theorem index_lt_target (H : Hyp M D L) : D ∈ L := by
  obtain ⟨i,hi,cf⟩ := H.singular.2
  rcases comparable H.cf.1 cf.1 with sub|sub
  · by_cases e : D = i
    · exact e.symm ▸ hi
    exact H.singular.1.1.1.1 _ hi _ (ord_cut H.cf.1 cf.1 sub e)
  by_cases e : i = D
  · exact e ▸ hi
  exact (H.cf.2.2 _ (ord_cut cf.1 H.cf.1 sub e) cf.2.1).elim

theorem index_infinite (W : Space M) (H : Hyp M D L) : Ω ⊆ D := by
  apply contains_omega H.cf.1
  intro fin
  obtain ⟨k,rfl⟩ := (natural _).mp (finite_below fin)
  obtain ⟨f,_,fn,cof⟩ := H.cf.2.1
  obtain ⟨z,hz,upper⟩ := finite_bound H.singular.1.1.1
    (infinite_limit W H.bound H.singular.1) k f fn
  obtain ⟨i,hi,y,_,e,k⟩ := cof z hz
  have yz := upper _ hi _ e
  exact k.elim (fun eq => mem_irrefl _ (eq ▸ yz)) (mem_asymm yz)

theorem large_index (inc : Ω ⊆ t) (k : Below M t b) : ¬ FiniteOrdinal b := by
  intro fin
  obtain ⟨d,rfl⟩ := (natural _).mp (finite_below fin)
  obtain ⟨f,_,inj⟩ := k
  have read (j : ℕ) : ∃ i : Fin d, pair (ord (j : Ordinal.{u})) (ord (i.val : Ordinal.{u})) ∈ f := by
    obtain ⟨y,e,_⟩ := inj.1.2 _ (inc (nat_in j))
    obtain ⟨a,ha,rfl⟩ := element (pair_mem_prod.mp (inj.1.1 e)).2
    obtain ⟨i,rfl⟩ := Ordinal.lt_omega0.mp (ha.trans (natCast_lt_omega0 d))
    exact ⟨⟨i,Nat.cast_lt.mp ha⟩,e⟩
  choose p e using read
  have one : Function.Injective p := by
    intro i j ij
    have u := e i
    rw [ij] at u
    exact Nat.cast_injective (ord_unique (inj.2 _ _ _ u (e j)))
  have := Finite.of_injective p one
  exact not_finite ℕ

theorem initials_unbounded (W : Space M) (H : Hyp M D L) : Unbounded M L := by
  intro x hx
  have o := H.singular.1.1.1
  have dl := index_lt_target H
  obtain ⟨t,ht,xt,dt⟩ := common_bound o (infinite_limit W H.bound H.singular.1) hx dl
  obtain ⟨b,bl,init,f,fm,inj,_⟩ := cardinal_inside W H.bound o ht
  have inc : Ω ⊆ t := fun _ h => o.2.1 _ ht _ dt _ (index_infinite W H h)
  have tb : Below M t b := ⟨f,fm,inj⟩
  have inf : Relative.Infinite M b := ⟨init,large_index inc tb⟩
  have ex : ∃ y ∈ L, b ∈ y ∧ Initial M y := by
    by_contra no
    have nt : Next M b L := ⟨bl,H.singular.1.1,fun y hy h => no ⟨y,hy,h⟩⟩
    exact (next_regular W H H.bound inf nt).2.2.2 _ dl H.cf.2.1
  obtain ⟨y,hy,by',iy⟩ := ex
  have ty : t ∈ y := by
    by_contra k
    have sub : y ⊆ t := by
      intro a ha
      rcases o.2.2 _ ht _ hy with e|e|e
      · exact (k e).elim
      · exact e.symm ▸ ha
      exact o.2.1 _ ht _ e _ ha
    exact iy.2 _ by' (restrict_below W (W.down H.bound hy) (W.down H.bound ht)
      (W.down H.bound bl) sub tb)
  exact ⟨y,hy,o.2.1 _ hy _ ty _ xt,iy⟩

end ClosedSites.Shared
end
