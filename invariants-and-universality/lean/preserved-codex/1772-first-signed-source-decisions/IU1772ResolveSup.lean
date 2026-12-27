import IU1772ResolveBuild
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

local notation "Top₀" => upper d₀ lbl
include lbl

local notation "T₀" => InternalForcing.carrier Top₀
local notation "O₀" => InternalForcing.orderCode Top₀
local notation "B₀'" => Caps M T₀ t

theorem fusion_limit (h : Hyp M D L) (hd : i ∈ D)
    (rm : R ∈ M) (p : (Top₀).Conditions) (high : Offers T₀ O₀ R t p.val) :
    ∃ q : (Top₀).Conditions, (Top₀).le q p ∧
      ∃ z ∈ t, Cof M z n ∧ LadderBelow T₀ O₀ R z q.val ∧
        ∀ j, ¬ UpperPoint M j z q.val := by
  have W := d₀.space
  have hn := indexed_part W (base_index W h) d₀.ordinal lbl.1
  have ht := indexed_part W (base_index W h) d₀.ordinal lbl.2.1
  obtain ⟨dn,reg,nt,_⟩ := d₀.true_labels hd lbl
  have rt := successor_regular W h hn reg dn hd ht nt
  obtain ⟨g,gm,go⟩ := jumps d₀ lbl h rt nt.1 rm p high
  obtain ⟨q,l,f,fm,fn,_,asc,dec,bound⟩ :=
    jump_merge d₀ lbl h rt nt.1 ⟨_,dn⟩ p gm go
  obtain ⟨z,zt,cz,below,cof⟩ := limit_ladder W hn reg dn hd ht.1 rt nt.1 fm fn asc
  obtain ⟨w,e,_⟩ := fn.2 D dn
  refine ⟨q,l,z,zt,cz,⟨⟨w,below _ _ e⟩,?_⟩,?_⟩
  · intro x xz
    obtain ⟨j,_,y,b,k⟩ := cof x xz
    obtain ⟨v,d,r⟩ := dec _ _ b
    exact ⟨y,below _ _ b,k,_,v.property,d,r⟩
  intro j m
  obtain ⟨l,k,b⟩ := bound j z m
  obtain ⟨s,u,r⟩ := larger W d₀.dom dn hd hn.1 reg k
  obtain ⟨a,fa,_⟩ := fn.2 _ u
  exact mem_asymm (below _ _ fa) (b _ u r _ fa)

def Blocked (C O t R q : ZFSet.{u}) :=
  ∃ k ∈ t, ∀ r ∈ C, pair r q ∈ O → ∀ y ∈ t, k ∈ y → pair y r ∉ R

def Resolve (M C O t n j R p : ZFSet.{u}) :=
  split M p fun q _ => Blocked C O t R q ∨
    ∃ z ∈ t, Traced M n j z p ∧ LadderBelow C O R z q

theorem raised (h : Hyp M D L) (hj : j ∈ e)
    (p : (P₀).Conditions) (r : (Top₀).Conditions) (ep : p.val = pair r.val b)
    (hz : z ∈ t) (cz : Cof M z n) (lad : LadderBelow T₀ O₀ R z r.val)
    (fresh : ∀ j, ¬ UpperPoint M j z r.val) :
    ∃ v : (P₀).Conditions, (P₀).le v p ∧ Resolve M T₀ O₀ t n j R v.val := by
  have W := d₀.space
  have hn := indexed_part W (base_index W h) d₀.ordinal lbl.1
  have ht := indexed_part W (base_index W h) d₀.ordinal lbl.2.1
  have he := W.down d₀.bound lbl.2.2.1
  obtain ⟨dn,reg,nt,_⟩ := d₀.true_labels hi lbl
  have dt := nt.2.1.1.1 _ nt.1 _ dn
  have rt := successor_regular W h hn reg dn hi ht nt
  obtain ⟨a,ha,f,hf,c,hc,g,hg,eq,u,l,coh⟩ := (d₀.site_iff hi lbl).mp p.property
  have er := (pair_inj.mp (ep.symm.trans eq)).1
  have fr (k) : pair k z ∉ f := fun m => fresh k (by
    rw [er]; exact split_iff.mpr ⟨ha,hf,m⟩)
  have low (k) : pair k z ∉ g := fun m => fr k (coh m)
  have jm := W.down he hj
  have am := insert_mem W jm ha
  have cm := insert_mem W jm hc
  have pm := W.pairing jm (W.down ht.1 hz)
  have fm := insert_mem W pm hf
  have gm := insert_mem W pm hg
  have big := insert_tier W d₀.dom dt hi ht.1 rt ht.1 he u hj hz fr
  have sml := insert_tier W d₀.dom dn hi hn.1 reg ht.1 he l hj hz low
  have sub : insert (pair j z) g ⊆ insert (pair j z) f := fun _ v =>
    mem_insert_iff.mpr ((mem_insert_iff.mp v).imp_right fun k => coh k)
  have pq : Prep M n t e (pack (insert j a) (insert (pair j z) f)
      (insert j c) (insert (pair j z) g)) :=
    rows_iff.mpr ⟨am,fm,cm,gm,big,sml,sub⟩
  have top := (top_iff d₀ lbl).mpr ⟨am,fm,big⟩
  have le : pair (pair (insert j a) (insert (pair j z) f)) r.val ∈ O₀ := by
    rw [er]
    exact (top_order d₀ lbl top ((top_iff d₀ lbl).mpr ⟨ha,hf,u⟩)).mpr (insert_lock fr)
  refine ⟨⟨_,(d₀.site_iff hi lbl).mpr pq⟩,
    (d₀.order_iff hi lbl).mpr ⟨pq,(d₀.site_iff hi lbl).mp p.property,?_⟩,
    split_iff.mpr ⟨W.pairing am fm,W.pairing cm gm,
      .inr ⟨_,hz,(trace_iff am fm cm gm).mpr ⟨cz,mem_insert _ _⟩,lad.1,?_⟩⟩⟩
  · rw [eq]
    exact rows_iff.mpr ⟨am,fm,cm,gm,rows_iff.mpr
      ⟨ha,hf,hc,hg,insert_lock fr,insert_lock low⟩⟩
  intro x k
  obtain ⟨y,yz,xy,v,vm,rv,yv⟩ := lad.2 _ k
  exact ⟨y,yz,xy,v,vm,(Top₀).trans (p := ⟨_,top⟩) (q := r) (r := ⟨_,vm⟩) le rv,yv⟩

theorem resolve_dense (h : Hyp M D L) (hj : j ∈ e) (rm : R ∈ M) (p : (P₀).Conditions) :
    ∃ v : (P₀).Conditions, (P₀).le v p ∧ Resolve M T₀ O₀ t n j R v.val := by
  obtain ⟨r,b,ep⟩ := top_part d₀ hi lbl p
  by_cases high : Offers T₀ O₀ R t r.val
  · obtain ⟨s,l,z,hz,cz,lad,fr⟩ := fusion_limit d₀ lbl h hi rm r high
    obtain ⟨q,k,eq⟩ := top_lift d₀ hi lbl p r s ep l
    obtain ⟨v,le,res⟩ := raised d₀ hi lbl h hj q s eq hz cz lad fr
    exact ⟨v,(P₀).trans le k,res⟩
  unfold Offers at high
  push Not at high
  obtain ⟨s,sm,sr,k,kt,bad⟩ := high
  obtain ⟨q,l,eq⟩ := top_lift d₀ hi lbl p r ⟨_,sm⟩ ep sr
  obtain ⟨_,_,_,_,c,cm,g,gm,u,_⟩ := (d₀.site_iff hi lbl).mp p.property
  have eb := (pair_inj.mp (ep.symm.trans u)).2
  refine ⟨q,l,?_⟩
  unfold Resolve
  rw [eq]
  exact split_iff.mpr ⟨d₀.space.down (Top₀).carrier_mem sm,
    eb.symm ▸ d₀.space.pairing cm gm,.inl ⟨k,kt,bad⟩⟩

end Fusion

end MixedBV.Ground.Relative.Native.Signed
end
