import IU1772SignedHeights
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 4600000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed
open IUActualGroundForcing ZFSet
variable {M D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}

/-! Extension of first graphs uses regularity in the same ground. -/
variable (W : Space M) (hd : D ∈ M) (dn : D ∈ n) (hi : i ∈ D)
    (hn : n ∈ M) (reg : Regular M n)
include W hd dn hi hn reg

theorem larger (hx : x ∈ n) : ∃ y ∈ n, x ∈ y := by
  by_contra h
  apply reg.2.2.2 _ dn
  refine ⟨_,W.prod hd (singleton_mem W (W.down hn hx)),⟨?_,?_⟩,?_⟩
  · intro e he
    obtain ⟨a,ha,b,hb,rfl⟩ := mem_prod.mp he
    exact pair_mem_prod.mpr ⟨ha,single_sub hx hb⟩
  · intro a ha
    exact ⟨x,pair_mem_prod.mpr ⟨ha,mem_singleton.mpr rfl⟩,
      fun _ he => mem_singleton.mp (pair_mem_prod.mp he).2⟩
  · intro y hy
    refine ⟨i,hi,x,hx,pair_mem_prod.mpr ⟨hi,mem_singleton.mpr rfl⟩,?_⟩
    rcases reg.1.1.2.2 _ hy _ hx with l | l | l
    · exact .inr l
    · exact .inl l
    · exact (h ⟨y,hy,l⟩).elim

theorem room (ha : SmallIn M n a) (hz : z ∈ M) (fresh : z ∉ a) :
    SmallIn M n (insert z a) := by
  obtain ⟨s,hs,o,F,hf,f,r⟩ := ha
  obtain ⟨k,hk,sk⟩ := larger W hd dn hi hn reg hs
  have sub := reg.1.1.2.1 k hk s sk
  have fr {u} (h : pair u s ∈ F) : False :=
    mem_asymm (pair_mem_prod.mp (f.1 h)).2 (pair_mem_prod.mp (f.1 h)).2
  refine ⟨k,hk,reg.1.1.sub hk,_,insert_mem W (W.pairing hz (W.down hn hs)) hf,⟨?_,?_⟩,?_⟩
  · intro w hw
    rcases mem_insert_iff.mp hw with rfl | e
    · exact pair_mem_prod.mpr ⟨mem_insert _ _,sk⟩
    obtain ⟨x,hx,y,hy,rfl⟩ := mem_prod.mp (f.1 e)
    exact pair_mem_prod.mpr ⟨mem_insert_of_mem _ hx,sub y hy⟩
  · intro x hx
    rcases mem_insert_iff.mp hx with rfl|e
    · refine ⟨s,mem_insert _ _,?_⟩
      intro y hy
      rcases mem_insert_iff.mp hy with eq|m
      · exact (pair_inj.mp eq).2
      · exact (fresh (pair_mem_prod.mp (f.1 m)).1).elim
    obtain ⟨y,l,r⟩ := f.2 _ e
    refine ⟨y,mem_insert_of_mem _ l,?_⟩
    intro b hb
    rcases mem_insert_iff.mp hb with eq|m
    · obtain ⟨rfl,_⟩ := pair_inj.mp eq
      exact (fresh e).elim
    exact r _ m
  · intro x y w h k
    rcases mem_insert_iff.mp h with h1|h2 <;> rcases mem_insert_iff.mp k with k1|k2
    · exact (pair_inj.mp (h1.trans k1.symm)).1
    · obtain ⟨_,rfl⟩ := pair_inj.mp h1
      exact (fr k2).elim
    · obtain ⟨_,rfl⟩ := pair_inj.mp k1
      exact (fr h2).elim
    exact r _ _ _ h2 k2

theorem grow (ht : t ∈ M) (hy : Pow M (prod t t) Y) (hz : z ∈ t)
    (h : pair a f ∈ first M n t Y) :
    ∃ b g, pair b g ∈ first M n t Y ∧ Induced b g a f ∧ pair z z ∈ g := by
  obtain ⟨sub,am,sm,fm,sq,loops,sym⟩ := (first_iff hy).mp h
  by_cases k : z ∈ a
  · exact ⟨a,f,h,⟨fun _ e => e,fun _ _ _ _ => Iff.rfl⟩,loops _ k⟩
  have m := W.down ht hz
  refine ⟨insert z a,insert (pair z z) f,(first_iff hy).mpr
    ⟨?_,insert_mem W m am,room W hd dn hi hn reg sm m k,insert_mem W (W.pairing m m) fm,?_,?_,?_⟩,
      ⟨fun _ e => mem_insert_of_mem _ e,?_⟩,mem_insert _ _⟩
  · intro x hx
    rcases mem_insert_iff.mp hx with rfl|e
    · exact hz
    exact sub e
  · intro x hx
    rcases mem_insert_iff.mp hx with rfl|e
    · exact pair_mem_prod.mpr ⟨mem_insert _ _,mem_insert _ _⟩
    obtain ⟨x,hx1,y,hy1,rfl⟩ := mem_prod.mp (sq e)
    exact pair_mem_prod.mpr ⟨mem_insert_of_mem _ hx1,mem_insert_of_mem _ hy1⟩
  · intro x hx
    rcases mem_insert_iff.mp hx with rfl|e
    · exact mem_insert _ _
    exact mem_insert_of_mem _ (loops _ e)
  · intro x _ y _ e
    rcases mem_insert_iff.mp e with eq|m
    · obtain ⟨rfl,rfl⟩ := pair_inj.mp eq
      exact mem_insert _ _
    obtain ⟨hx,hy⟩ := pair_mem_prod.mp (sq m)
    exact mem_insert_of_mem _ (sym _ hx _ hy m)
  · intro x hx y _
    refine ⟨fun e => ?_,fun h => mem_insert_of_mem _ h⟩
    rcases mem_insert_iff.mp e with e'|e'
    · obtain ⟨rfl,_⟩ := pair_inj.mp e'
      exact (k hx).elim
    exact e'

end MixedBV.Ground.Relative.Native.Signed
end
