import CardinalLimit

/-! Select fresh pairs in increasing square layers by the ground recursion. -/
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


def Fresh (i f a : ZFSet.{u}) := ∀ j ∈ i, pair j a ∉ f

def Layer (n A i f a : ZFSet.{u}) :=
  Fresh i f a ∧ ∃ t ∈ n, a ∈ prod t t ∧ ∀ k ∈ t, ∀ b ∈ A, b ∈ prod k k → ¬ Fresh i f b

section
variable {A : Type (u+1)} {c : Env M A} {d e l s t : A → ZFSet.{u}} (W : Space M)
include W
def freshTest (hi : Slot c d) (hf : Slot c e) (ha : Slot c l) :
    Test c (fun v => Fresh (d v) (e v) (l v)) :=
  Test.every W hi (Test.edge W Slot.new ha.up hf.up).not

def layerTest (hn : Slot c d) (ha : Slot c e) (hi : Slot c l) (hf : Slot c s)
    (hx : Slot c t) : Test c (fun v => Layer (d v) (e v) (l v) (s v) (t v)) :=
  (freshTest W hi hf hx).and
    (Test.someIn W hn ((Test.prod W Slot.new Slot.new hx.up).and
      (Test.every W Slot.new (Test.every W ha.up.up
        ((Test.prod W Slot.new.up Slot.new.up Slot.new).imp
          (freshTest W hi.up.up.up hf.up.up.up Slot.new).not)))))
end

theorem layer_defined (W : Space M) (hm : n ∈ M) (ha : X ∈ M) :
    Defined M n X (Layer n X) := by
  intro Y ym
  have v := two hm ha
  exact relation W (W.prod hm ym) ha v _
    (splitTest W Slot.new.up
      (fun (w : ZFSet.{u} × ZFSet.{u} × ZFSet.{u}) i f => Layer n X i f w.1)
      (layerTest W (parameter v 0).up.up.up.up (parameter v 1).up.up.up.up
        Slot.new.up Slot.new Slot.new.up.up))

theorem common_bound (o : OrdinalSet n) (lim : Limit n) (hx : x ∈ n) (hy : y ∈ n) :
    ∃ z ∈ n, x ∈ z ∧ y ∈ z := by
  rcases o.2.2 _ hx _ hy with lt|eq|gt
  · obtain ⟨z,hz,yz⟩ := lim.2 y hy
    exact ⟨z,hz,o.2.1 _ hz _ yz _ lt,yz⟩
  · obtain ⟨z,hz,yz⟩ := lim.2 y hy
    exact ⟨z,hz,eq.symm ▸ yz,yz⟩
  obtain ⟨z,hz,xz⟩ := lim.2 x hx
  exact ⟨z,hz,xz,o.2.1 _ hz _ xz _ gt⟩

theorem rev_index (W : Space M) (hm : n ∈ M) (ix : Indexed M i)
    (fm : f ∈ M) (funf : IsFunc i X f)
    (full : ∀ a ∈ n, ¬ Fresh i f a) : Below M n i := by
  let R := pairSep (fun a j => pair j a ∈ f) n i
  have v := two hm fm
  have rm : R ∈ M := relation W hm ix.1 v _
    (Test.edge W Slot.new Slot.new.up (parameter v 1).up.up)
  apply thin_relation W hm ix rm
  · intro a ha
    have ex := full a ha
    unfold Fresh at ex
    push Not at ex
    obtain ⟨j,hj,e⟩ := ex
    exact ⟨j,hj,rel_pair.mpr ⟨ha,hj,e⟩⟩
  intro x y j xj yj
  obtain ⟨_,ji,jx⟩ := rel_pair.mp xj
  exact (funf.2 j ji).unique jx (rel_pair.mp yj).2.2

theorem layer_enum (W : Space M) (H : Hyp M D L) (hm : n ∈ M)
    (inf : Relative.Infinite M n) :
    ∃ f ∈ M, Governed n (prod n n) f (Layer n (prod n n)) := by
  have lim := infinite_limit W hm inf
  have o := inf.1.1
  have ix := initial_index W hm inf
  have ax := Indexed.product W H ix ix
  refine recursive W hm o ax (layer_defined W hm ax.1) ?_
  intro i hi f fm gov
  obtain ⟨z,hz,_⟩ := lim.1
  have ex : ∃ x ∈ n, Fresh i f (pair x z) := by
    by_contra! no
    let R := pairSep (fun x j => pair j (pair x z) ∈ f) n i
    have v := two fm (W.down hm hz)
    have im := W.down hm hi
    have rm : R ∈ M := relation W hm im v _
      (markTest W Slot.new Slot.new.up (parameter v 1).up.up (parameter v 0).up.up)
    apply inf.1.2 _ hi
    refine thin_relation W hm (indexed_part W ix o hi) rm ?_ ?_
    · intro x hx
      have k := no _ hx
      unfold Fresh at k
      push Not at k
      obtain ⟨j,hj,e⟩ := k
      exact ⟨j,hj,rel_pair.mpr ⟨hx,hj,e⟩⟩
    intro x y j p q
    obtain ⟨_,ji,u⟩ := rel_pair.mp p
    exact (pair_inj.mp ((gov.1.2 j ji).unique u (rel_pair.mp q).2.2)).1
  obtain ⟨x,hx,k⟩ := ex
  obtain ⟨t,ht,xt,zt⟩ := common_bound o lim hx hz
  obtain ⟨j,⟨hj,⟨a,ha,aj,new⟩,low⟩,_⟩ :=
    o.least (d := fun j => ∃ a ∈ prod n n, a ∈ prod j j ∧ Fresh i f a)
      ⟨t,ht,_,pair_mem_prod.mpr ⟨hx,hz⟩,pair_mem_prod.mpr ⟨xt,zt⟩,k⟩
  exact ⟨a,ha,new,j,hj,aj,fun u hu b hb k e => low u hu ⟨b,hb,k,e⟩⟩

theorem layer_small (o : OrdinalSet n) (lim : Limit n)
    (g : Governed n (prod n n) f (Layer n (prod n n)))
    (ha : a ∈ prod n n) (miss : Fresh n f a) :
    ∃ t ∈ n, Injects n (prod t t) f := by
  obtain ⟨x,hx,y,hy,rfl⟩ := mem_prod.mp ha
  obtain ⟨t,ht,xt,yt⟩ := common_bound o lim hx hy
  refine ⟨t,ht,⟨?_,g.1.2⟩,?_⟩
  · intro p hp
    obtain ⟨i,hi,b,_,rfl⟩ := mem_prod.mp (g.1.1 hp)
    obtain ⟨_,j,hj,aj,least⟩ := g.2 i hi b hp
    refine pair_mem_prod.mpr ⟨hi,?_⟩
    rcases o.2.2 _ hj _ ht with lt|eq|gt
    · obtain ⟨u,hu,v,hv,rfl⟩ := mem_prod.mp aj
      exact pair_mem_prod.mpr ⟨o.2.1 _ ht _ lt _ hu,o.2.1 _ ht _ lt _ hv⟩
    · exact eq ▸ aj
    exact (least _ gt _ (pair_mem_prod.mpr ⟨hx,hy⟩) (pair_mem_prod.mpr ⟨xt,yt⟩)
      (fun k hk e => miss k (o.1 _ hi _ hk) (part_pair.mp e).1)).elim
  intro i j b p q
  obtain ⟨hi,hb⟩ := pair_mem_prod.mp (g.1.1 p)
  have hj := (pair_mem_prod.mp (g.1.1 q)).1
  rcases o.2.2 _ hi _ hj with k|e|k
  · exact ((g.2 _ hj _ q).1 _ k (part_pair.mpr ⟨p,k,hb⟩)).elim
  · exact e
  exact ((g.2 _ hi _ p).1 _ k (part_pair.mpr ⟨q,k,hb⟩)).elim

end ClosedSites.Shared
end
