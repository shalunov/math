import WordMasks1796

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 24000000
set_option maxRecDepth 8000

namespace IU1796.Lower
open IU16410 IU16410.ZFCModel IU16410.SINMetric IU16411 IU1796.Ground IU1796.History Classical
variable {M : ZFCModel.{0}} {X k : M.obj}
variable {G H : GroupCode M} {x y z p q n m i j a b D L F K : M.obj}
variable {v s l r u w A B C : M.obj}

theorem zip_prod (H : GroupCode M) (f : M.Map A D H.carrier) (g : M.Map B D H.carrier) :
    ∃ C, M.Map C D H.carrier ∧ ∀ i, M.mem i D → M.app C i = H.prod (M.app A i) (M.app B i) := by
  obtain ⟨R,h⟩ := M.relate D H.carrier (push A (push B (M.env H.mul)))
    (fun s => ∃ a b, M.atPair (s 2) (s 0) a ∧ M.atPair (s 3) (s 0) b ∧
      Ground.Mult M (s 4) a b (s 1)) (by unfold Ground.Mult; sets16410)
  change M.Rel D H.carrier R (fun i c => ∃ a b, M.atPair A i a ∧ M.atPair B i b ∧
    Ground.Mult M H.mul a b c) at h
  obtain ⟨C,m,t⟩ := ZFCModel.select h (fun _ hi => ⟨_,product_mem H (f.2 _ hi).1 (g.2 _ hi).1,
    _,_,(f.2 _ hi).2,(g.2 _ hi).2,(mult_iff H (f.2 _ hi).1 (g.2 _ hi).1).mpr rfl⟩)
  refine ⟨C,m,?_⟩
  intro i hi
  obtain ⟨a,b,p,q,r⟩ := t _ hi
  rw [map_at f p,map_at g q]
  exact ((mult_iff H (pair_domain f p).2 (pair_domain g q).2).mp r).symm

theorem interchange (h : Abelian H) (ha : M.mem a H.carrier) (hb : M.mem b H.carrier)
    (hx : M.mem x H.carrier) (hy : M.mem y H.carrier) :
    H.prod (H.prod a x) (H.prod b y) = H.prod (H.prod a b) (H.prod x y) := by
  rw [group_assoc H ha hx (product_mem H hb hy),← group_assoc H hx hb hy,h _ _ hx hb,
    group_assoc H hb hx hy,group_assoc H ha hb (product_mem H hx hy)]

theorem word_zip (h : Abelian H) (hn : M.mem n M.omega)
    (m : M.Map l n H.carrier) (p : WordValue H l n H.id)
    (k : M.Map r n H.carrier) (q : WordValue H r n H.id) :
    ∃ w, M.Map w n H.carrier ∧ WordValue H w n H.id ∧
      ∀ i, M.mem i n → M.app w i = H.prod (M.app l i) (M.app r i) := by
  obtain ⟨w,g,j⟩ := zip_prod H m k
  obtain ⟨a,u,x⟩ := p
  obtain ⟨b,v,y⟩ := q
  obtain ⟨z,t,d⟩ := zip_prod H u.map v.map
  have unit : H.prod H.id H.id = H.id := (H.unit_law _ H.unit_mem).1
  refine ⟨w,g,⟨z,⟨t,?_,?_⟩,?_⟩,j⟩
  · rw [d _ (nat_pos (M.laws.infinity.1.2 _ hn) (succ_ne _ _)),u.start,v.start,unit]
  · intro i hi
    have b' := (M.mem_succ _ _).mpr (.inl hi)
    have v' := (M.mem_succ _ _).mpr (step_le (M.omega_ord.1 _ hn _ hi) hn hi)
    rw [d _ v',d _ b',u.step _ hi,v.step _ hi,j _ hi]
    exact interchange h (u.map.2 _ b').1 (v.map.2 _ b').1 (m.2 _ hi).1 (k.2 _ hi).1
  have e := d _ (pair_domain u.map x).1
  rw [map_at u.map x,map_at v.map y,unit] at e
  exact e ▸ (t.2 _ (pair_domain u.map x).1).2

theorem mask_step (h : Abelian H) (hn : M.mem n M.omega) (a : Mask H n v r i)
    (b : Mask H n v r (M.singleton i)) : Mask H n v r (M.succ i) := by
  obtain ⟨l,m,p,f⟩ := a
  obtain ⟨y,k,q,g⟩ := b
  obtain ⟨w,t,z,d⟩ := word_zip h hn m p k q
  refine ⟨w,t,z,?_⟩
  intro j hj
  rw [d _ hj,M.mem_succ]
  have u := g _ hj
  rw [singleton_read] at u
  constructor
  · rintro (e|e)
    · rw [u.2 (fun a => not_self _ _ (a ▸ e))]
      exact (H.unit_law _ (m.2 _ hj).1).2.trans ((f _ hj).1 e)
    rw [(f _ hj).2 (fun a => not_self _ _ (e ▸ a))]
    exact (H.unit_law _ (k.2 _ hj).1).1.trans (u.1 e)
  intro e
  rw [u.2 (fun y => e (.inr y))]
  exact (H.unit_law _ (m.2 _ hj).1).2.trans ((f _ hj).2 (fun y => e (.inl y)))

end IU1796.Lower
