import IU1772ResolveGraphs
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

theorem unpack_tier (W : Space M) (hm : I ∈ M) (he : e ∈ M) (ht : t ∈ M)
    {a₀ f₀ : El I → ZFSet.{u}} (c : Encoded M (fun i => pair (a₀ i) (f₀ i)))
    (tiers : ∀ i, Tier M e t n (a₀ i) (f₀ i)) :
    Encoded M a₀ ∧ Encoded M f₀ := by
  obtain ⟨A,ha⟩ := W.power he
  obtain ⟨F,hf⟩ := W.power (W.prod he ht)
  have m (i) := Encoded.mem W c i
  have parts (i) : a₀ i ∈ M ∧ f₀ i ∈ M := by
    have v := W.down (m i) (show ({a₀ i,f₀ i} : ZFSet.{u}) ∈ pair (a₀ i) (f₀ i) from mem_pair.mpr (.inr rfl))
    exact ⟨W.down v (mem_pair.mpr (.inl rfl)),W.down v (mem_pair.mpr (.inr rfl))⟩
  refine unpack W hm ha.1 hf.1 (fun i => (ha.2 _).mpr ⟨(parts i).1,(tiers i).1⟩)
    (fun i => (hf.2 _).mpr ⟨(parts i).2,?_⟩) c
  intro z k
  obtain ⟨j,u,y,w,rfl⟩ := mem_prod.mp ((tiers i).2.1 k)
  exact pair_mem_prod.mpr ⟨(tiers i).1 u,w⟩

theorem base_index (W : Space M) (H : Hyp M D L) : Indexed M L :=
  ⟨H.bound,L,H.bound,H.singular.1,identity_below W H.bound (fun _ k => k)⟩

variable (d₀ : Data M D L V T E J X Y) (hi : i ∈ D) (lbl : Labels L V T E i n t e)
local notation "P₀" => Bank.site (Data.bank d₀) hi

theorem site_index (H : Hyp M D L) : Indexed M (P₀).carrier := by
  have W := d₀.space
  have l := base_index W H
  have X' := Indexed.power W H l d₀.supports
  have Y' := Indexed.power W H (Indexed.product W H l l) d₀.incidences
  have p := Indexed.product W H X' Y'
  refine Indexed.sub W (Indexed.product W H p p) (P₀).carrier_mem ?_
  exact fun _ m => (fiber_iff.mp m).1

include lbl
theorem site_closed (H : Hyp M D L) : ClosedAt P₀ n := by
  have W := d₀.space
  have cx := fun {x} (m : x ∈ L) => indexed_part W (base_index W H) d₀.ordinal m
  have hn := cx lbl.1
  have ht := cx lbl.2.1
  have he := cx lbl.2.2.1
  obtain ⟨dn,reg,nt,_⟩ := d₀.true_labels hi lbl
  intro I small v enc cmp
  have im := W.down hn.1 small
  have sl : Summable M I n := fun {_ _} hu hr => regular_sum W H hn reg hu hr small
  have su : Summable M I t := fun {_ _} hu hr => successor_sum W H hn reg dn hi ht nt hu hr
    (nt.2.1.1.1 _ nt.1 _ small)
  have all (j) : ∃ a f b g, (v j).val = pack a f b g ∧ Prep M n t e (pack a f b g) := by
    have p := (d₀.site_iff hi lbl).mp (v j).property
    obtain ⟨a,_,f,_,b,_,g,_,e,_⟩ := p
    exact ⟨a,f,b,g,e,e ▸ (d₀.site_iff hi lbl).mp (v j).property⟩
  choose a f b g val using all
  have eq (j) := (val j).1
  have m (j) := rows_iff.mp (show ReadRows M (pack (a j) (f j) (b j) (g j))
    (fun a f b g => Tier M e t t a f ∧ Tier M e t n b g ∧ g ⊆ f) from (val j).2)
  have levels (j) := (m j).2.2.2.2
  have r (j) : pack (a j) (f j) (b j) (g j) ∈ reservoir X Y :=
    eq j ▸ (show (v j).val ∈ reservoir X Y from (fiber_iff.mp (v j).property).1)
  have xy := W.prod d₀.supports.1 d₀.incidences.1
  have c : Encoded M (fun j => pair (pair (a j) (f j)) (pair (b j) (g j))) := (funext eq) ▸ enc
  obtain ⟨u,w⟩ := unpack W im xy xy (fun j => (pair_mem_prod.mp (r j)).1)
    (fun j => (pair_mem_prod.mp (r j)).2) c
  obtain ⟨ca,cf⟩ := unpack_tier W im he.1 ht.1 u (fun j => (levels j).1)
  obtain ⟨cb,cg⟩ := unpack_tier W im he.1 ht.1 w (fun j => (levels j).2.1)
  have both {j k} (le : (P₀).le (v j) (v k)) :
      Lock (a j) (f j) (a k) (f k) ∧ Lock (b j) (g j) (b k) (g k) := by
    have l := ((d₀.order_iff hi lbl).mp le).2.2
    rw [eq j,eq k] at l
    exact (rows_iff.mp (rows_iff.mp l).2.2.2.2).2.2.2.2
  obtain ⟨A,am,F,fm,_,mf,up,ul⟩ := merge_tier W im he ht su ca cf (fun j => (levels j).1)
    (fun j k => (cmp j k).imp (fun l => (both l).1) (fun l => (both l).1))
  obtain ⟨B,bm,G,gm,_,mg,lo,ll⟩ := merge_tier W im he ht sl cb cg (fun j => (levels j).2.1)
    (fun j k => (cmp j k).imp (fun l => (both l).2) (fun l => (both l).2))
  have sub : G ⊆ F := by
    intro z hz
    obtain ⟨j,hj⟩ := (mg z).mp hz
    exact (mf z).mpr ⟨j,(levels j).2.2 hj⟩
  have p : Prep M n t e (pack A F B G) := rows_iff.mpr ⟨am,fm,bm,gm,up,lo,sub⟩
  refine ⟨⟨_,(d₀.site_iff hi lbl).mpr p⟩,?_⟩
  intro j
  unfold InternalForcing.le
  rw [eq j]
  obtain ⟨l,k,s,y,_⟩ := m j
  exact (d₀.order_iff hi lbl).mpr ⟨p,(val j).2,rows_iff.mpr
    ⟨am,fm,bm,gm,rows_iff.mpr ⟨l,k,s,y,ul j,ll j⟩⟩⟩

end Fusion

end MixedBV.Ground.Relative.Native.Signed
end
