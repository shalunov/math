import IU1772CeilingNames
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 5000000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.Ceiling
open IUActualGroundForcing ZFSet Thin Spines Hulls Fusion.Uniform
variable {M N D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}
variable {d h l s Z I B₀ : ZFSet.{u}}
variable {P : InternalForcing M}
variable {S Z₀ Q Γ Ξ Ω Δ χ κ τ μ : ZFSet.{u}}


def View (N s z x y j : ZFSet.{u}) :=
  split N z fun i r => ∃ U ∈ N, ∃ f ∈ N, Transitive U ∧ Injects U s f ∧
    pair x i ∈ f ∧ pair y j ∈ f ∧ Presents s U f r

def viewTest {α : Type (u+1)} {ctx : Env N α} {a b c d l : α → ZFSet.{u}}
    (W : Space N) (hs : Slot ctx a) (hz : Slot ctx b) (hx : Slot ctx c)
    (hy : Slot ctx d) (hj : Slot ctx l) :
    Test ctx (fun v => View N (a v) (b v) (c v) (d v) (l v)) :=
  splitTest W hz (fun v i r => ∃ U ∈ N, ∃ f ∈ N, Transitive U ∧ Injects U (a v) f ∧
    pair (c v) i ∈ f ∧ pair (d v) (l v) ∈ f ∧ Presents (a v) U f r)
    (((transTest W Slot.new.up).and ((Test.inj W Slot.new.up hs.up.up.up.up Slot.new).and
      ((Test.edge W hx.up.up.up.up Slot.new.up.up.up Slot.new).and
        ((Test.edge W hy.up.up.up.up hj.up.up.up.up Slot.new).and
         (presentsTest W hs.up.up.up.up Slot.new.up Slot.new Slot.new.up.up))))).ex.ex)

theorem view_unique (o : OrdinalSet s)
    (p : View N s z x y j) (l : View N s z x w j) : y = w := by
  obtain ⟨i,_,r,_,rfl,U,_,f,_,t,b,_,a,h⟩ := p
  obtain ⟨_,_,V,_,g,_,k,d,_,c,m⟩ := split_iff.mp l
  have step : s ∈ insert s s := mem_insert _ _
  have ord : OrdinalSet (insert s s) := by
    refine ⟨?_,?_,?_⟩
    · intro x h' y e
      rcases mem_insert_iff.mp h' with rfl|l'
      · exact mem_insert_of_mem _ e
      exact mem_insert_of_mem _ (o.1 _ l' _ e)
    · intro x h'
      rcases mem_insert_iff.mp h' with rfl|l'
      · exact o.1
      exact o.2.1 x l'
    intro x a' y b'
    rcases mem_insert_iff.mp a' with rfl|a' <;> rcases mem_insert_iff.mp b' with rfl|b'
    · exact .inr (.inl rfl)
    · exact .inr (.inr b')
    · exact .inl a'
    exact o.2.2 _ a' _ b'
  have lift {U f} (j : Injects U s f) (p : Presents s U f r) :
      Presents (insert s s) U f (r ∩ prod s s) := by
    intro a _ b _
    rw [mem_inter,pair_mem_prod]
    refine ⟨fun k => (p _ k.2.1 _ k.2.2).mp k.1,fun k => ?_⟩
    obtain ⟨x,hx,y,hy,l,u,e⟩ := k
    have x' := (pair_mem_prod.mp (j.1.1 l)).2
    have y' := (pair_mem_prod.mp (j.1.1 u)).2
    exact ⟨(p _ x' _ y').mpr ⟨x,hx,y,hy,l,u,e⟩,x',y'⟩
  exact unique_read ord step step t b (lift b h) k d (lift d m) a c

theorem view_down (h : View N s z x y j) (wy : w ∈ y) : ∃ k ∈ s, View N s z x w k := by
  obtain ⟨i,im,r,rm,rfl,U,um,f,fm,t,g,p,q,d⟩ := h
  obtain ⟨k,kf,_⟩ := g.1.2 _ (t _ (pair_mem_prod.mp (g.1.1 q)).1 wy)
  exact ⟨k,(pair_mem_prod.mp (g.1.1 kf)).2,i,im,r,rm,rfl,U,um,f,fm,t,g,p,kf,d⟩

end MixedBV.Ground.Relative.Native.Signed.Fusion.Ceiling
end
