import IU1772ResolveFamily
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

variable {a₀ f₀ : El I → ZFSet.{u}}

theorem merge_tier (W : Space M) (hm : I ∈ M) (he : Indexed M e) (ht : Indexed M t)
    (sum : Summable M I n) (ca : Encoded M a₀) (cf : Encoded M f₀)
    (levels : ∀ i, Tier M e t n (a₀ i) (f₀ i))
    (chain : ∀ i j, Lock (a₀ i) (f₀ i) (a₀ j) (f₀ j) ∨ Lock (a₀ j) (f₀ j) (a₀ i) (f₀ i)) :
    ∃ a ∈ M, ∃ f ∈ M, Merged a₀ a ∧ Merged f₀ f ∧ Tier M e t n a f ∧
      ∀ i, Lock a f (a₀ i) (f₀ i) := by
  have sa := fun i => (levels i).1
  have sf (i) : f₀ i ⊆ prod e t := by
    intro z hz
    obtain ⟨j,hj,w,hw,rfl⟩ := mem_prod.mp ((levels i).2.1 hz)
    exact pair_mem_prod.mpr ⟨sa i hj,hw⟩
  obtain ⟨a,am,ma⟩ := Encoded.merge W hm he.1 ca sa
  obtain ⟨f,fm,mf⟩ := Encoded.merge W hm (W.prod he.1 ht.1) cf sf
  have ax (i) : a₀ i ⊆ a := fun _ l => (ma _).mpr ⟨i,l⟩
  have fx (i) : f₀ i ⊆ f := fun _ l => (mf _).mpr ⟨i,l⟩
  refine ⟨a,am,f,fm,ma,mf,⟨?_,?_,Merged.small W hm he sum ca sa (fun i => (levels i).2.2.1) ma,?_⟩,?_⟩
  · intro j hj
    obtain ⟨i,v⟩ := (ma _).mp hj
    exact sa i v
  · intro z hz
    obtain ⟨i,v⟩ := (mf _).mp hz
    obtain ⟨j,hj,w,hw,rfl⟩ := mem_prod.mp ((levels i).2.1 v)
    exact pair_mem_prod.mpr ⟨ax i hj,hw⟩
  · intro j hj
    have jm := W.down he.1 hj
    refine ⟨payload_mem' W ht.1 fm jm,Merged.small W hm ht sum (Encoded.row W hm ht.1 jm cf)
      (fun _ _ k => (payload_iff.mp k).1) (fun i => ((levels i).2.2.2 j hj).2) ?_⟩
    intro z
    constructor
    · intro p
      obtain ⟨m,k⟩ := payload_iff.mp p
      obtain ⟨i,e⟩ := (mf _).mp k
      exact ⟨i,payload_iff.mpr ⟨m,e⟩⟩
    rintro ⟨i,l⟩
    exact payload_iff.mpr ((payload_iff.mp l).imp_right (fun e => fx i e))
  · intro i
    refine ⟨ax i,fx i,?_⟩
    intro j hj k hk ne y
    refine ⟨?_,fun h => ⟨fx i h.1,fx i h.2⟩⟩
    rintro ⟨jy,ky⟩
    obtain ⟨l,pl⟩ := (mf _).mp jy
    obtain ⟨r,pr⟩ := (mf _).mp ky
    have both : ∃ u, pair j y ∈ f₀ u ∧ pair k y ∈ f₀ u := by
      rcases chain l r with v|v
      · exact ⟨l,pl,v.2.1 pr⟩
      exact ⟨r,v.2.1 pl,pr⟩
    obtain ⟨u,h⟩ := both
    rcases chain i u with v|v
    · exact ⟨v.2.1 h.1,v.2.1 h.2⟩
    exact (v.2.2 _ hj _ hk ne y).mp h

def ClosedAt (P : InternalForcing M) (n : ZFSet.{u}) :=
  ∀ I ∈ n, ∀ v : El I → P.Conditions, Encoded M (fun i => (v i).val) →
    (∀ i j, P.le (v i) (v j) ∨ P.le (v j) (v i)) → ∃ p, ∀ i, P.le p (v i)

theorem closed_pair (W : Space M) (P Q : InternalForcing M) (hn : n ∈ M)
    (l : ClosedAt P n) (r : ClosedAt Q n) : ClosedAt (together W P Q) n := by
  intro I hi v enc cmp
  have all (i) : ∃ p : P.Conditions, ∃ q : Q.Conditions, (v i).val = pair p.val q.val := by
    obtain ⟨x,hx,y,hy,k⟩ := mem_prod.mp (v i).property
    exact ⟨⟨x,hx⟩,⟨y,hy⟩,k⟩
  choose p q eq using all
  have m : Encoded M (fun i => pair (p i).val (q i).val) := (funext eq) ▸ enc
  obtain ⟨cp,cq⟩ := unpack W (W.down hn hi) P.carrier_mem Q.carrier_mem
    (fun i => (p i).property) (fun i => (q i).property) m
  have lower {i j} (le : (together W P Q).le (v i) (v j)) :
      P.le (p i) (p j) ∧ Q.le (q i) (q j) := by
    unfold InternalForcing.le at le
    rw [eq,eq] at le
    exact (together_le W P Q (p i).property (q i).property (p j).property (q j).property).mp le
  obtain ⟨a,ha⟩ := l I hi p cp (fun i j => (cmp i j).imp (fun k => (lower k).1) (fun k => (lower k).1))
  obtain ⟨b,hb⟩ := r I hi q cq (fun i j => (cmp i j).imp (fun k => (lower k).2) (fun k => (lower k).2))
  refine ⟨⟨_,pair_mem_prod.mpr ⟨a.property,b.property⟩⟩,?_⟩
  intro i
  unfold InternalForcing.le
  rw [eq i]
  exact (together_le W P Q a.property b.property (p i).property (q i).property).mpr ⟨ha i,hb i⟩

end Fusion

end MixedBV.Ground.Relative.Native.Signed
end
