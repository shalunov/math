import IU1772ThinOver
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 5000000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.Thin
open IUActualGroundForcing ZFSet
variable {M N D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}
variable {d h l s Z I B₀ : ZFSet.{u}}
variable {P : InternalForcing M}


variable (d₀ : Data M D L V T E J X Y) (hi : i ∈ D) (lbl : Labels L V T E i n t e)
local notation "P₀" => Bank.site (Data.bank d₀) hi
local notation "U₀" => upper d₀ lbl
variable {G : Set (Bank.site (Data.bank d₀) hi).Conditions} (gen : Generic (Bank.site (Data.bank d₀) hi) G)
local notation "G₀" => upperFilter P₀ U₀ G
local notation "N₀" => extension U₀ G₀
variable (B : GroundZF M)

local notation "gu₀" => upper_generic d₀ hi lbl gen
local notation "Q₀" => quotient P₀ U₀ B gu₀
local notation "H₀" => residual P₀ U₀ B gu₀ G
local notation "ori" => original P₀ U₀ B gu₀

theorem padded_cc (H : Hyp M D L) (sh : NoShort M N₀ t) :
    PaddedCC Q₀ t := by
  have W := d₀.space
  have W' := generic_space B gu₀
  have sub := ground_subset_extension U₀ (B.basic.checkFragment U₀) gu₀
  have hn := indexed_part W (base_index W H) d₀.ordinal lbl.1
  have ht := indexed_part W (base_index W H) d₀.ordinal lbl.2.1
  have he := indexed_part W (base_index W H) d₀.ordinal lbl.2.2.1
  obtain ⟨dn,reg,nt,_⟩ := d₀.true_labels hi lbl
  intro F fm fn pad
  have all (j : El t) : ∃ p : (Q₀).Conditions, pair j.val p.val ∈ F := by
    obtain ⟨p,h,_⟩ := fn.2 _ j.property
    exact ⟨⟨p,(pair_mem_prod.mp (fn.1 h)).2⟩,h⟩
  choose p edge using all
  have parts (j : El t) : ∃ a f b g : ZFSet.{u}, (p j).val = pack a f b g := by
    obtain ⟨a,_,f,_,b,_,g,_,eq,_⟩ := (d₀.site_iff hi lbl).mp (ori (p j)).property
    exact ⟨a,f,b,g,eq⟩
  choose a f b g eq using parts
  have read (j : El t) : Prep M n t e (pack (a j) (f j) (b j) (g j)) := by
    rw [← eq]
    exact (d₀.site_iff hi lbl).mp (ori (p j)).property
  have up (j : El t) : b j ⊆ a j := by
    have k := pad _ _ (edge j)
    rw [eq] at k
    exact (rows_iff.mp k).2.2.2.2
  have res (j : El t) : pack (a j) (f j) (b j) (g j) ∈ reservoir X Y := by
    rw [← eq]
    exact (fiber_iff.mp (ori (p j)).property).1
  have enc : Encoded N₀ (fun j => pair (pair (a j) (f j)) (pair (b j) (g j))) := by
    refine ⟨F,fm,?_⟩
    intro j z
    change pair j.val z ∈ F ↔ z = pack (a j) (f j) (b j) (g j)
    rw [← eq]
    exact ⟨fun h => (fn.2 _ j.property).unique h (edge j),fun e => e.symm ▸ edge j⟩
  have xm := d₀.supports.1
  have ym := d₀.incidences.1
  have m := sub (W.prod xm ym)
  have l (j) := (pair_mem_prod.mp (res j)).1
  have r (j) := (pair_mem_prod.mp (res j)).2
  obtain ⟨s,u⟩ := unpack W' (sub ht.1) m m l r enc
  obtain ⟨_,cf⟩ := unpack W' (sub ht.1) (sub xm) (sub ym)
    (fun j => (pair_mem_prod.mp (l j)).1) (fun j => (pair_mem_prod.mp (l j)).2) s
  obtain ⟨cb,cg⟩ := unpack W' (sub ht.1) (sub xm) (sub ym)
    (fun j => (pair_mem_prod.mp (r j)).1) (fun j => (pair_mem_prod.mp (r j)).2) u
  have com (j k) : CommonTop (a j) (f j) (a k) (f k) := by
    obtain ⟨c,v,_,l⟩ := joint_top d₀ hi lbl gen B (p j) (p k) (eq j) (eq k)
    exact ⟨c,v,l⟩
  have u (j) := rows_iff.mp (read j)
  obtain ⟨j,k,jk,x,y⟩ := delta W W' sub sh H hn reg dn hi ht nt he xm
    (fun j => (pair_mem_prod.mp (l j)).1) (fun j => (pair_mem_prod.mp (r j)).1)
    (fun j => (u j).2.1) (fun j => (u j).2.2.2.1) cf cb cg
    (fun j => (u j).2.2.2.2.1) (fun j => (u j).2.2.2.2.2.1)
    up (fun j => (u j).2.2.2.2.2.2) com
  exact ⟨j.val,j.property,k.val,k.property,jk,p j,p k,edge j,edge k,
    merge_over d₀ hi lbl gen B hn.1 reg (p j) (p k) (eq j) (eq k) x y⟩

end MixedBV.Ground.Relative.Native.Signed.Fusion.Thin
end
