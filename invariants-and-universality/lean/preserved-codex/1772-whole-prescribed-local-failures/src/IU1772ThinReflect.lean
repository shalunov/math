import IU1772ThinLocks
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


theorem reflect_both (W : Space N) (tm : t ∈ N) (rt : Regular N t) (nt : n ∈ t)
    (reg : Regular N n) (dn : D ∈ n) (hi : i ∈ D)
    (rm : R ∈ N) (b : Bounded t R) (am : A ∈ N) (p : Bounded t A) :
    ∃ z ∈ t, High z z ∧ (∃ y, y ∈ z) ∧ Cof N z n ∧
      Reflects t R z ∧ Reflects t (leastBound t A) z := by
  have h : High t t := fun _ k => larger W (W.down tm nt) nt dn tm rt k
  have l := least_bounded rt.1.1 h p
  have q : Bounded t (R ∪ leastBound t A) := by
    intro j jt
    obtain ⟨x,xm,u⟩ := b _ jt
    obtain ⟨y,ym,v⟩ := l _ jt
    obtain ⟨k,kt,e,f⟩ := join_cut rt.1.1 h xm ym
    exact ⟨_,kt,fun _ m g => (mem_union.mp g).elim
      (fun w => rt.1.1.2.1 _ kt _ e _ (u _ m w))
      (fun w => rt.1.1.2.1 _ kt _ f _ (v _ m w))⟩
  obtain ⟨z,k,cf,_⟩ := reflecting W tm rt nt reg dn hi (W.union rm (least_mem W tm am)) q nt
  obtain ⟨zt,hz,ne,s⟩ := mem_sep.mp k
  exact ⟨_,zt,hz,ne,cf,fun _ i _ y f => s _ i _ y (mem_union.mpr (.inl f)),
    fun _ i _ y f => s _ i _ y (mem_union.mpr (.inr f))⟩

variable {a b f g : El t → ZFSet.{u}}

theorem reflected_locks (W : Space N) (ht : Indexed N t) (ot : OrdinalSet t)
    (hn : n ∈ N) (em : e ∈ N) (am : A ∈ N)
    (top : ∀ j, Tier M e t t (a j) (f j)) (low : ∀ j, Tier M e t n (b j) (g j))
    (pad : ∀ j, b j ⊆ a j) (sub : ∀ j, g j ⊆ f j)
    (com : ∀ i j, CommonTop (a i) (f i) (a j) (f j))
    (r : Matrix e A b) (s : Matrix (prod e t) L g) (u : Matrix (prod e t) R f)
    (bd : Bounded t (cap t e R)) (d : El t) (high : High d.val d.val)
    (ne : ∃ x, x ∈ d.val) (cf : Cof N d.val n)
    (cl : Reflects t (pioneers t e A L) d.val)
    (cp : Reflects t (leastBound t (cap t e R)) d.val)
    (bm : b d ∈ N) (gm : g d ∈ N)
    (sm : SmallIn N n (b d)) (sg : SmallIn N n (g d)) :
    ∃ j : El t, j.val ∈ d.val ∧
      Lock (b j ∪ b d) (g j ∪ g d) (b j) (g j) ∧
      Lock (b j ∪ b d) (g j ∪ g d) (b d) (g d) := by
  have oz := ot.sub d.property
  have hz := indexed_part W ht ot d.property
  obtain ⟨k,kz,root⟩ := root_cut (e := e) W hn hz oz cf ne am bm sm
  obtain ⟨l,lz,pt⟩ := point_cut W hn hz oz cf ne em gm sg
  obtain ⟨v,vz,kv,lv⟩ := join_cut oz high kz lz
  obtain ⟨i,iz,m⟩ := repeat_at ot d.property cl vz
  let w : El t := ⟨i,ot.1 _ d.property _ iz⟩
  obtain ⟨h,hh,q⟩ := cap_cut ot d.property cp bd top u w iz
  obtain ⟨p,pz,vp,hp⟩ := join_cut oz high vz hh
  obtain ⟨y,yz,eq⟩ := repeat_at ot d.property cl pz
  let j : El t := ⟨y,ot.1 _ d.property _ yz⟩
  have shared (x) (xd : x ∈ b d) (xj : x ∈ b j) : x ∈ collect e v A := by
    have xe := (low j).1 xj
    obtain ⟨_,c,ck,e⟩ := collect_iff.mp (root x xd
      (collect_iff.mpr ⟨xe,y,yz,(r.read j xe).mp xj⟩))
    exact collect_iff.mpr ⟨xe,c,oz.2.1 _ vz _ kv _ ck,e⟩
  have anchor (x) (xd : x ∈ b d) (xj : x ∈ b j) : x ∈ a w := by
    have xe := (low j).1 xj
    exact pad w ((r.read w xe).mpr ((m x (shared x xd xj)).1.mp ((r.read d xe).mp xd)))
  have agree (x) (xd : x ∈ b d) (xj : x ∈ b j) (z) (zp : z ∈ p) :
      pair x z ∈ g d ↔ pair x z ∈ g j := by
    obtain ⟨xe,c,cv,bx⟩ := collect_iff.mp (shared x xd xj)
    have xt := pair_mem_prod.mpr ⟨xe,ot.1 _ d.property _ (oz.1 _ pz _ zp)⟩
    have xp := collect_iff.mpr ⟨xe,c,oz.2.1 _ pz _ vp _ cv,bx⟩
    exact (s.read d xt).trans (((eq x xp).2 z zp).trans (s.read j xt).symm)
  have old (x z) (b : pair x z ∈ f w) : z ∈ p := oz.2.1 _ pz _ hp _ (q x z b)
  obtain ⟨o,oz',bj⟩ := cap_cut ot d.property cp bd top u j yz
  have cross (x a z) (g₁ : pair x z ∈ g d) (g₂ : pair a z ∈ g j) : z ∈ p := by
    have ze := oz.1 _ oz' _ (bj _ _ (sub j g₂))
    have xe := (low d).1 (pair_mem_prod.mp ((low d).2.1 g₁)).1
    exact oz.2.1 _ pz _ vp _ (oz.2.1 _ vz _ lv _ (pt _ xe _ ze g₁))
  refine ⟨j,yz,union_lock (low j) (low d) ⟨fun x h r y k => (agree x r h y k).symm,
    fun _ _ _ i l => cross _ _ _ l i,?_⟩,?_⟩
  · intro x xj a aj ne z l h
    exact bound_locked (com d w) old (sub d)
      (anchor x (pair_mem_prod.mp ((low d).2.1 l)).1 xj)
      (anchor a (pair_mem_prod.mp ((low d).2.1 h)).1 aj) ne l h
  have union_comm (u v : ZFSet.{u}) : u ∪ v = v ∪ u :=
    ZFSet.ext fun _ => mem_union.trans (or_comm.trans mem_union.symm)
  rw [union_comm (b j),union_comm (g j)]
  refine union_lock (low d) (low j) ⟨agree,cross,?_⟩
  intro x xd a ad ne z l h
  exact bound_locked (com j w) old (sub j)
    (anchor x xd (pair_mem_prod.mp ((low j).2.1 l)).1)
    (anchor a ad (pair_mem_prod.mp ((low j).2.1 h)).1) ne l h

end MixedBV.Ground.Relative.Native.Signed.Fusion.Thin
end
