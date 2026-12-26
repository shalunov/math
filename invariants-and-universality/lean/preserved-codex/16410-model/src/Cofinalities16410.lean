import OrdinalFacts16410

/-! Internal regularity of ω₁ and cofinalities of limit alephs. -/
set_option autoImplicit false
set_option warningAsError true
namespace IU16410.ZFCModel
universe u
variable (M : ZFCModel.{u})

/-- A purported small cofinal family of countable ordinals would
give an internal injection of ω₁ into ω × ω. -/
theorem regular_one : M.Cofinality M.omegaOne M.omegaOne := by
  have spec := M.laws.omegaOne_spec
  have ord := spec.1.1
  have inf : M.InfiniteCard M.omegaOne := ⟨spec.1,.inr spec.2.1⟩
  refine ⟨spec.1,?_,?_⟩
  · obtain ⟨r,hr⟩ := M.relate M.omegaOne M.omegaOne (M.env M.omega)
      (fun s => s 0 = s 1) (by sets16410)
    obtain ⟨g,hg,e⟩ := select hr (fun x hx => ⟨x,hx,rfl⟩)
    exact ⟨g,hg,fun x hx => ⟨x,hx,.inl (e x hx)⟩⟩
  · rintro b hb ⟨f,hf,cof⟩
    obtain ⟨j,hj,inj⟩ := below_one hb
    obtain ⟨C,hC⟩ := M.cartesian M.omegaOne M.omega
    obtain ⟨r,hr⟩ := M.relate b (M.power C) (push f (M.env M.omega))
      (fun s => ∃ a, M.atPair (s 2) (s 0) a ∧
        (M.Map (s 1) a (s 3) ∧ M.InjOn (s 1) a)) (by sets16410)
    change M.Rel b (M.power C) r (fun i g => ∃ a, M.atPair f i a ∧
      M.Map g a M.omega ∧ M.InjOn g a) at hr
    obtain ⟨H,hH,e⟩ := select hr (fun i hi => by
      have a := (hf.2 i hi).1
      obtain ⟨g,hg,ig⟩ := below_one a
      refine ⟨g,(M.laws.power_spec _ _).mpr ?_,_,(hf.2 i hi).2,hg,ig⟩
      intro t ht
      obtain ⟨x,hx,eq⟩ := hg.1 _ ht
      exact (hC t).mpr ⟨_,_,ord.1 _ a _ hx,(hg.2 _ hx).1,eq⟩)
    have seq (i) (hi : M.mem i b) :
        M.Map (M.app H i) (M.app f i) M.omega ∧ M.InjOn (M.app H i) (M.app f i) := by
      obtain ⟨a,p,q⟩ := e _ hi
      rw [map_at hf p]
      exact q
    obtain ⟨A,hA⟩ := M.cartesian M.omega M.omega
    apply smaller spec.1 spec.2.1
    refine trans (B := A) ?_ (M.omega_square hA)
    obtain ⟨d,hd⟩ := M.relate M.omegaOne A (push j (M.env H))
      (fun s => ∃ i g m n, M.atPair (s 2) i m ∧ M.atPair (s 3) i g ∧
        M.atPair g (s 0) n ∧ s 1 = M.ordered m n) (by sets16410)
    change M.Rel M.omegaOne A d (fun x y => ∃ i g m n, M.atPair j i m ∧ M.atPair H i g ∧
      M.atPair g x n ∧ y = M.ordered m n) at hd
    apply disjoint_codes hd
    · intro x hx
      obtain ⟨y,hy,hxy⟩ := larger inf hx
      obtain ⟨i,hi,p⟩ := cof y hy
      have u : M.mem x (M.app f i) :=
        p.elim (fun t => t ▸ hxy) fun t => ord.2.1 _ (hf.2 _ hi).1 _ t _ hxy
      have v := (seq _ hi).1.2 _ u
      exact ⟨_,(hA _).mpr ⟨_,_,(hj.2 _ hi).1,v.1,rfl⟩,_,_,_,_,(hj.2 _ hi).2,
        (hH.2 _ hi).2,v.2,rfl⟩
    · rintro x y z _ _ _ ⟨i,g,m,n,a,p,q,rfl⟩ ⟨l,h,u,v,a',p',q',w⟩
      obtain ⟨rfl,rfl⟩ := ordered_inj (M := M) w
      have hi := (pair_domain hj a).1
      have eq := inj _ _ hi (pair_domain hj a').1 ((map_at hj a).trans (map_at hj a').symm)
      subst l
      have eg := map_at hH p
      have eh := map_at hH p'
      subst g h
      obtain ⟨hg,ig⟩ := seq _ hi
      exact ig _ _ (pair_domain hg q).1 (pair_domain hg q').1
        ((map_at hg q).trans (map_at hg q').symm)

theorem aleph_cofinal (a k : M.obj) (ha : M.InfiniteCard a)
    (r : M.IsAleph a k) :
    ∃ f, M.Map f a k ∧ (∀ i, M.mem i a → M.InfiniteCard (M.app f i)) ∧
      (∀ i j, M.mem i a → M.mem j a → (M.mem i j ↔ M.mem (M.app f i) (M.app f j))) ∧
      ∀ x, M.mem x k → ∃ j, M.mem j a ∧ M.mem x (M.app f j) := by
  obtain ⟨hk,f,hf,inc,ran⟩ := r
  have ok := hk.1.1
  have oa := ha.1.1
  have z : M.mem M.empty a := ha.2.elim (fun t => t.symm ▸ M.laws.infinity.1.1)
    fun t => oa.1 _ t _ M.laws.infinity.1.1
  have inf (i) (hi : M.mem i a) := ((ran _).mpr ⟨i,hi,rfl⟩).2
  have omega : M.mem M.omega k := by
    rcases (inf _ z).2 with e|e
    · rw [← e]
      exact (hf.2 _ z).1
    · exact ok.1 _ (hf.2 _ z).1 _ e
  have cof (x) (hx : M.mem x k) : ∃ j, M.mem j a ∧ M.mem x (M.app f j) := by
    obtain ⟨d,cd,eq,le⟩ := initial (ord_mem ok hx)
    have hd := le.elim (fun t => t.symm ▸ hx : d = x → M.mem d k) (fun t => ok.1 _ hx _ t)
    have bound (j) (hj : M.mem j a) (hdj : M.mem d (M.app f j)) :
        M.mem x (M.app f j) := by
      have imposs (h : M.sub (M.app f j) x) : False :=
        smaller (inf _ hj).1 hdj (trans (sub_bound h) (small_of_equinum eq))
      rcases ok.2.2 _ _ hx (hf.2 _ hj).1 with e|e|e
      · exact (imposs (by rw [e]; exact fun _ h => h)).elim
      · exact e
      · exact (imposs (ok.2.1 _ hx _ e)).elim
    by_cases p : M.mem d M.omega
    · refine ⟨_,z,bound _ z ?_⟩
      rcases (inf _ z).2 with t|t
      · rw [t]; exact p
      · exact (inf _ z).1.1.1 _ t _ p
    · have h : M.InfiniteCard d := ⟨cd,(ok.2.2 _ _ hd omega).imp_right
        fun t => t.elim (fun u => (p u).elim) id⟩
      obtain ⟨i,hi,rfl⟩ := (ran d).mp ⟨hd,h⟩
      obtain ⟨j,hj,hij⟩ := larger ha hi
      exact ⟨j,hj,bound _ hj ((inc _ _ hi hj).mp hij)⟩
  exact ⟨f,hf,inf,inc,cof⟩

theorem limit_cof (a k : M.obj) (ha : M.InfiniteCard a) (reg : M.Cofinality a a)
    (r : M.IsAleph a k) : M.Cofinality a k := by
  have ok := r.1.1.1
  obtain ⟨f,hf,_,inc,cof⟩ := M.aleph_cofinal a k ha r
  refine ⟨ha.1,⟨f,hf,?_⟩,?_⟩
  · intro x hx
    obtain ⟨j,hj,e⟩ := cof x hx
    exact ⟨j,hj,.inr e⟩
  · rintro b hb ⟨g,hg,h⟩
    obtain ⟨d,hd⟩ := M.relate b a (push g (M.env f))
      (fun s => ∃ x y, M.atPair (s 2) (s 0) x ∧ M.atPair (s 3) (s 1) y ∧ M.mem x y)
      (by sets16410)
    change M.Rel b a d (fun i j => ∃ x y, M.atPair g i x ∧ M.atPair f j y ∧ M.mem x y) at hd
    obtain ⟨t,ht,p⟩ := select hd fun i hi => by
      obtain ⟨j,hj,q⟩ := cof _ (hg.2 _ hi).1
      exact ⟨j,hj,_,_,(hg.2 _ hi).2,(hf.2 _ hj).2,q⟩
    refine reg.2.2 b hb ⟨t,ht,?_⟩
    intro l hl
    obtain ⟨i,hi,q⟩ := h _ (hf.2 _ hl).1
    obtain ⟨x,y,u,v,w⟩ := p i hi
    have ex := map_at hg u
    have ey := map_at hf v
    subst x y
    refine ⟨i,hi,.inr ((inc _ _ hl (ht.2 _ hi).1).mpr ?_)⟩
    exact q.elim (fun e => e.symm ▸ w) fun e => ok.2.1 _ (hf.2 _ (ht.2 _ hi).1).1 _ w _ e

end IU16410.ZFCModel
