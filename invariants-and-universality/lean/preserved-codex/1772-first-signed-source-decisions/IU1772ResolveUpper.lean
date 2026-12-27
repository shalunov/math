import IU1772ResolveGroundClubs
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

variable (d₀ : Data M D L V T E J X Y) (hi : i ∈ D) (lbl : Labels L V T E i n t e)
local notation "P₀" => Bank.site (Data.bank d₀) hi

def topSet (M X Y t e : ZFSet.{u}) := pairSep (Tier M e t t) X Y

def upper (d₀ : Data M D L V T E J X Y) (lbl : Labels L V T E i n t e) : InternalForcing M := by
  have W := d₀.space
  have v := two (W.down d₀.bound lbl.2.2.1) (W.down d₀.bound lbl.2.1)
  have m : topSet M X Y t e ∈ M := relation W d₀.supports.1 d₀.incidences.1 v _
    (tierTest W (parameter v 0).up.up (parameter v 1).up.up (parameter v 1).up.up
       Slot.new.up Slot.new)
  refine internal W m (fun p q => ComparePairs M p q Lock) (relation W m m v _
    (cmpTest W Slot.new.up Slot.new (fun _ => Lock)
      (lockTest W Slot.new.up.up.up Slot.new.up.up Slot.new.up Slot.new))) ?_ ?_
  · intro z hz
    obtain ⟨a,ha,f,hf,rfl,_⟩ := mem_pairSep.mp hz
    have am := W.down d₀.supports.1 ha
    have fm := W.down d₀.incidences.1 hf
    exact (cmp_iff am fm am fm).mpr Lock.refl
  intro x _ y _ z _ h k
  obtain ⟨a,ha,f,hf,rfl,b,_,g,_,rfl,u⟩ := h
  obtain ⟨_,_,c,hc,r,hr,rfl,l⟩ := split_iff.mp k
  exact (cmp_iff ha hf hc hr).mpr (Lock.trans u l)

local notation "Top₀" => upper d₀ lbl

theorem top_iff : pair a f ∈ (Top₀).carrier ↔
    a ∈ M ∧ f ∈ M ∧ Tier M e t t a f := by
  change pair a f ∈ topSet M X Y t e ↔ _
  refine rel_pair.trans ?_
  constructor
  · exact fun ⟨k,l,u⟩ => ⟨d₀.space.down d₀.supports.1 k,d₀.space.down d₀.incidences.1 l,u⟩
  rintro ⟨am,fm,u⟩
  have ae : a ⊆ L := fun _ h => d₀.ordinal.1 _ lbl.2.2.1 _ (u.1 h)
  refine ⟨(d₀.supports.2 _).mpr ⟨am,ae⟩,(d₀.incidences.2 _).mpr ⟨fm,?_⟩,u⟩
  intro x k
  obtain ⟨j,l,y,w,rfl⟩ := mem_prod.mp (u.2.1 k)
  exact pair_mem_prod.mpr ⟨ae l,d₀.ordinal.1 _ lbl.2.1 _ w⟩

theorem top_order {a f b g : ZFSet.{u}}
    (p : pair a f ∈ (Top₀).carrier) (q : pair b g ∈ (Top₀).carrier) :
    pair (pair a f) (pair b g) ∈ (Top₀).orderCode ↔ Lock a f b g := by
  obtain ⟨am,fm,_⟩ := (top_iff d₀ lbl).mp p
  obtain ⟨bm,gm,_⟩ := (top_iff d₀ lbl).mp q
  exact rel_pair.trans ((and_iff_right p).trans ((and_iff_right q).trans (cmp_iff am fm bm gm)))

theorem top_index (h : Hyp M D L) : Indexed M (Top₀).carrier := by
  have W := d₀.space
  have l := base_index W h
  have X' := Indexed.power W h l d₀.supports
  have Y' := Indexed.power W h (Indexed.product W h l l) d₀.incidences
  exact Indexed.sub W (Indexed.product W h X' Y') (Top₀).carrier_mem rel_sub

def UpperPoint (M j z p : ZFSet.{u}) := split M p fun _ f => pair j z ∈ f

theorem top_merge (h : Hyp M D L) (rt : Regular M t)
    (it : I ∈ t) (v : El I → (Top₀).Conditions)
    (enc : Encoded M (fun i => (v i).val))
    (cmp : ∀ i j, (Top₀).le (v i) (v j) ∨ (Top₀).le (v j) (v i)) :
    ∃ q : (Top₀).Conditions, (∀ i, (Top₀).le q (v i)) ∧
      ∀ j z, UpperPoint M j z q.val → ∃ i, UpperPoint M j z (v i).val := by
  have W := d₀.space
  have ht := indexed_part W (base_index W h) d₀.ordinal lbl.2.1
  have he := indexed_part W (base_index W h) d₀.ordinal lbl.2.2.1
  have m := W.down ht.1 it
  have all (i) : ∃ a f, (v i).val = pair a f ∧ pair a f ∈ (Top₀).carrier := by
    obtain ⟨a,ha,f,hf,rfl',u⟩ := mem_pairSep.mp (v i).property
    exact ⟨a,f,rfl',rel_pair.mpr ⟨ha,hf,u⟩⟩
  choose a f r using all
  have eq (i) := (r i).1
  have l (i) := (top_iff d₀ lbl).mp (r i).2
  have pa : Encoded M (fun i => pair (a i) (f i)) := (funext eq) ▸ enc
  obtain ⟨ca,cf⟩ := unpack_tier W m he.1 ht.1 pa (fun i => (l i).2.2)
  have locks {i j} (k : (Top₀).le (v i) (v j)) : Lock (a i) (f i) (a j) (f j) := by
    unfold InternalForcing.le at k
    rw [eq,eq] at k
    exact (top_order d₀ lbl (r i).2 (r j).2).mp k
  have sum : Summable M I t := fun {_ _} u r => regular_sum W h ht rt u r it
  obtain ⟨A,am,F,fm,_,merge,u,le⟩ := merge_tier W m he ht sum ca cf (fun i => (l i).2.2)
    (fun i j => (cmp i j).imp locks locks)
  have q := (top_iff d₀ lbl).mpr ⟨am,fm,u⟩
  refine ⟨⟨_,q⟩,?_,?_⟩
  · intro i
    change pair (pair A F) (v i).val ∈ (Top₀).orderCode
    rw [eq]
    exact (top_order d₀ lbl q (r i).2).mpr (le i)
  intro j z k
  obtain ⟨i,p⟩ := (merge _).mp (split_iff.mp k).2.2
  refine ⟨i,?_⟩
  rw [eq]
  exact split_iff.mpr ⟨(l i).1,(l i).2.1,p⟩

end Fusion

end MixedBV.Ground.Relative.Native.Signed
end
