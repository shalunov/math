import IU1772ResolveInsert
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

/- This lemma concerns clubs belonging to M, before the preparation. -/
theorem club_point (W : Space M) (hn : Indexed M n) (reg : Regular M n)
    (dn : D ∈ n) (hi : i ∈ D) (ht : t ∈ M) (rt : Regular M t) (nt : n ∈ t)
    (hc : C ∈ M) (cl : Club t C) (hk : k ∈ t) :
    ∃ z ∈ t, z ∈ C ∧ Cof M z n ∧ k ∈ z := by
  have o := rt.1.1
  have high : High t (C \ k) := by
    intro x hx
    rcases o.2.2 _ hx _ hk with l|l|l
    · obtain ⟨y,yc,r⟩ := cl.2.1 _ hk
      exact ⟨_,mem_sdiff.mpr ⟨yc,mem_asymm r⟩,o.2.1 _ (cl.1 yc) _ r _ l⟩
    · subst x
      obtain ⟨y,yc,r⟩ := cl.2.1 _ hk
      exact ⟨_,mem_sdiff.mpr ⟨yc,mem_asymm r⟩,r⟩
    obtain ⟨y,yc,r⟩ := cl.2.1 _ hx
    exact ⟨_,mem_sdiff.mpr ⟨yc,mem_asymm (o.2.1 _ (cl.1 yc) _ r _ l)⟩,r⟩
  obtain ⟨f,fm,fn,asc,all⟩ := ladder W ht rt nt (diff_mem W hc (W.down ht hk))
    (fun _ m => cl.1 (mem_sdiff.mp m).1) high
  obtain ⟨z,zt,c,b,up⟩ := limit_ladder W hn reg dn hi ht rt nt fm fn asc
  obtain ⟨y,p,_⟩ := fn.2 _ dn
  have yz := b _ _ p
  obtain ⟨yc,r⟩ := mem_sdiff.mp (all _ _ p)
  refine ⟨z,zt,cl.2.2 _ zt ⟨y,yz⟩ ?_,c,?_⟩
  · intro x l
    obtain ⟨j,_,v,u,h⟩ := up x l
    exact ⟨v,b _ _ u,(mem_sdiff.mp (all _ _ u)).1,h⟩
  rcases o.2.2 _ hk _ (cl.1 yc) with h|h|h
  · exact o.2.1 _ zt _ yz _ h
  · exact h.symm ▸ yz
  exact (r h).elim

def GroundHits (M n t e R : ZFSet.{u}) :=
  ∀ j ∈ e, ∀ C ∈ M, Club t C → ∀ x ∈ t, ∃ z ∈ C, x ∈ z ∧ Cof M z n ∧ pair j z ∈ R

variable (d₀ : Data M D L V T E J X Y) (hi : i ∈ D) (lbl : Labels L V T E i n t e)
local notation "P₀" => Bank.site (Data.bank d₀) hi

include lbl

theorem ground_dense (h : Hyp M D L) (hj : j ∈ e) (hc : C ∈ M) (cl : Club t C)
    (hx : x ∈ t) (p : (P₀).Conditions) :
    ∃ q : (P₀).Conditions, (P₀).le q p ∧ ∃ z ∈ C, x ∈ z ∧ Traced M n j z q.val := by
  have W := d₀.space
  have hn := indexed_part W (base_index W h) d₀.ordinal lbl.1
  have ht := indexed_part W (base_index W h) d₀.ordinal lbl.2.1
  have he := W.down d₀.bound lbl.2.2.1
  obtain ⟨dn,reg,nt,_⟩ := d₀.true_labels hi lbl
  have dt := nt.2.1.1.1 _ nt.1 _ dn
  have rt := successor_regular W h hn reg dn hi ht nt
  obtain ⟨a,ha,f,hf,b,hb,g,hg,ep,u,l,coh⟩ := (d₀.site_iff hi lbl).mp p.property
  obtain ⟨k,hk,bd⟩ := tier_bound W h ht rt ha hf u
  obtain ⟨y,hy,xl,kl⟩ : ∃ y ∈ t, (x = y ∨ x ∈ y) ∧ (k = y ∨ k ∈ y) := by
    rcases rt.1.1.2.2 _ hx _ hk with s|s|s
    · exact ⟨_,hk,.inr s,.inl rfl⟩
    · exact ⟨_,hk,.inl s,.inl rfl⟩
    exact ⟨_,hx,.inl rfl,.inr s⟩
  obtain ⟨z,zt,zc,cz,yz⟩ := club_point W hn reg dn hi ht.1 rt nt.1 hc cl hy
  have o := rt.1.1
  have lim {w} (r : w = y ∨ w ∈ y) : w ∈ z :=
    r.elim (fun h => h.symm ▸ yz) (fun h => o.2.1 _ zt _ yz _ h)
  have fresh (j) : pair j z ∉ f := fun k => mem_asymm (lim kl) (bd _ _ k)
  have low (j) : pair j z ∉ g := fun k => fresh j (coh k)
  have jm := W.down he hj
  have am := insert_mem W jm ha
  have bm := insert_mem W jm hb
  have pm := W.pairing jm (W.down ht.1 zt)
  have fm := insert_mem W pm hf
  have gm := insert_mem W pm hg
  have big := insert_tier W d₀.dom dt hi ht.1 rt ht.1 he u hj zt fresh
  have sml := insert_tier W d₀.dom dn hi hn.1 reg ht.1 he l hj zt low
  have sub : insert (pair j z) g ⊆ insert (pair j z) f := fun _ v =>
    mem_insert_iff.mpr ((mem_insert_iff.mp v).imp_right fun k => coh k)
  have pq : Prep M n t e (pack (insert j a) (insert (pair j z) f)
      (insert j b) (insert (pair j z) g)) :=
    rows_iff.mpr ⟨am,fm,bm,gm,big,sml,sub⟩
  refine ⟨⟨_,(d₀.site_iff hi lbl).mpr pq⟩,
    (d₀.order_iff hi lbl).mpr ⟨pq,(d₀.site_iff hi lbl).mp p.property,?_⟩,
    z,zc,lim xl,(trace_iff am fm bm gm).mpr ⟨cz,mem_insert _ _⟩⟩
  rw [ep]
  exact rows_iff.mpr ⟨am,fm,bm,gm,rows_iff.mpr
    ⟨ha,hf,hb,hg,insert_lock fresh,insert_lock low⟩⟩

theorem ground_hits (h : Hyp M D L) {G : Set (P₀).Conditions} (hG : Generic P₀ G)
    (read : TrimRead P₀ G n t e R) : GroundHits M n t e R := by
  intro j hj C hc cl x hx
  have W := d₀.space
  have v := ((two (W.down d₀.bound lbl.1) (W.down (W.down d₀.bound lbl.2.2.1) hj)).cons
    (W.down (W.down d₀.bound lbl.2.1) hx)).cons hc
  obtain ⟨A,am,ok⟩ := select W (P₀).carrier_mem v
    (Test.someIn W (parameter v 0)
      ((Test.mem (parameter v 1).up Slot.new).and
        (traceTest W (parameter v 2).up (parameter v 3).up Slot.new input.up)))
  have sub : A ⊆ (P₀).carrier := fun _ k => ((ok _).mp k).1
  have dense (p : (P₀).Conditions) : ∃ q, (P₀).le q p ∧ q.val ∈ A := by
    obtain ⟨q,l,r⟩ := ground_dense d₀ hi lbl h hj hc cl hx p
    exact ⟨q,l,(ok _).mpr ⟨q.property,r⟩⟩
  obtain ⟨q,gq,r⟩ := hG.meets am sub dense
  obtain ⟨z,c,k,cz,w⟩ := ((ok _).mp r).2
  exact ⟨z,c,k,cz,(read.2 _ hj _ (cl.1 c)).mpr ⟨cz,q,gq,w⟩⟩

end Fusion

end MixedBV.Ground.Relative.Native.Signed
end
