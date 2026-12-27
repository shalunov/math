import IU1772ResolveStep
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

theorem cap_read (p : (Top₀).Conditions) (yt : y ∈ t) :
    pair p.val y ∈ B₀' ↔ (∀ j x, UpperPoint M j x p.val → x ∈ y) := by
  obtain ⟨a,_,f,_,k,_⟩ := mem_pairSep.mp p.property
  have cp : pair a f ∈ T₀ := k ▸ p.property
  obtain ⟨am,fm,u⟩ := (top_iff d₀ lbl).mp cp
  rw [k]
  change pair (pair a f) y ∈ pairSep _ _ _ ↔ _
  rw [rel_pair,split_iff]
  constructor
  · rintro ⟨_,_,_,_,l⟩ j x e
    have m := (split_iff.mp e).2.2
    obtain ⟨ja,xt⟩ := pair_mem_prod.mp (u.2.1 m)
    exact l _ ja _ xt m
  exact fun h => ⟨cp,yt,am,fm,fun j _ x _ m => h j x (split_iff.mpr ⟨am,fm,m⟩)⟩

theorem jump_merge (h : Hyp M D L) (rt : Regular M t)
    (it : I ∈ t) (ne : ∃ i, i ∈ I) (p : (Top₀).Conditions) (gm : g ∈ M)
    (go : Governed I (prod T₀ t) g (Jump M T₀ O₀ t B₀' R p.val)) :
    ∃ q : (Top₀).Conditions, (Top₀).le q p ∧
      ∃ f ∈ M, IsFunc I t f ∧
      (∀ j ∈ I, ∀ s z, pair j (pair s z) ∈ g → pair q.val s ∈ O₀ ∧ pair j z ∈ f) ∧
      Ascending I f ∧
      (∀ i y, pair i y ∈ f → ∃ v : (Top₀).Conditions, (Top₀).le q v ∧ pair y v.val ∈ R) ∧
      ∀ j x, UpperPoint M j x q.val → ∃ i ∈ I, ∀ k ∈ I, i ∈ k →
        ∀ w, pair k w ∈ f → x ∈ w := by
  have W := d₀.space
  have ht := W.down d₀.bound lbl.2.1
  have im := W.down ht it
  have pts (i : El I) : ∃ v : (Top₀).Conditions, ∃ y ∈ t, pair i.val (pair v.val y) ∈ g := by
    obtain ⟨z,k,_⟩ := go.1.2 _ i.property
    obtain ⟨a,ha,y,m,rfl⟩ := mem_prod.mp (pair_mem_prod.mp (go.1.1 k)).2
    exact ⟨⟨_,ha⟩,_,m,k⟩
  choose v y pts' using pts
  have yt (i) := (pts' i).1
  have m (i) := (pts' i).2
  have enc : Encoded M (fun i => pair (v i).val (y i)) := ⟨_,gm,fun i _ =>
    ⟨fun k => (go.1.2 _ i.property).unique k (m i),fun e => e.symm ▸ m i⟩⟩
  obtain ⟨ev,ey⟩ := unpack W im (Top₀).carrier_mem ht (fun i => (v i).property) yt enc
  have r (i : El I) := (split_iff.mp (go.2 _ i.property _ (m i))).2.2
  have both (i j : El I) (k : j.val ∈ i.val) :=
    (r i).2.2 _ k _ (v j).property _ (yt j)
      (part_pair.mpr ⟨m j,k,pair_mem_prod.mpr ⟨(v j).property,yt j⟩⟩)
  have cmp (i j) : (Top₀).le (v i) (v j) ∨ (Top₀).le (v j) (v i) := by
    rcases (rt.1.1.sub it).2.2 _ i.property _ j.property with k|k|k
    · exact .inr (both j i k).1
    · rw [show i = j from Subtype.ext k]
      exact .inl ((Top₀).refl _)
    exact .inl (both i j k).1
  obtain ⟨q,l,all⟩ := top_merge d₀ lbl h rt it v ev cmp
  obtain ⟨f,fm,fn,eq⟩ := encoded_fn W im ht ey yt
  obtain ⟨a,ha⟩ := ne
  have uniq {j w} (hj : j ∈ I) (k : pair j w ∈ f) := (fn.2 j hj).unique k (eq ⟨j,hj⟩)
  refine ⟨q,(Top₀).trans (l ⟨a,ha⟩) (r ⟨a,ha⟩).1,f,fm,fn,?_,?_,?_,?_⟩
  · intro j hj s z jg
    obtain ⟨rfl,rfl⟩ := pair_inj.mp ((go.1.2 j hj).unique jg (m ⟨j,hj⟩))
    exact ⟨l ⟨j,hj⟩,eq ⟨j,hj⟩⟩
  · intro j hj i ij x z k d
    have hi := (rt.1.1.sub it).1 _ hj _ ij
    rw [uniq hi k,uniq hj d]
    exact (both ⟨j,hj⟩ ⟨i,hi⟩ ij).2.1
  · intro i w k
    have hi := (pair_mem_prod.mp (fn.1 k)).1
    rw [uniq hi k]
    exact ⟨_,l ⟨i,hi⟩,(r ⟨i,hi⟩).2.1⟩
  intro j x px
  obtain ⟨i,s⟩ := all j x px
  refine ⟨_,i.property,?_⟩
  intro k hk ik w b
  rw [uniq hk b]
  exact (cap_read d₀ lbl _ (yt ⟨k,hk⟩)).mp (both ⟨k,hk⟩ i ik).2.2 _ _ s

end Fusion

end MixedBV.Ground.Relative.Native.Signed
end
