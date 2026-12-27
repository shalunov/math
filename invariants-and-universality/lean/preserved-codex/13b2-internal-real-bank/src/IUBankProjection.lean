import IUBankStationary

/-! Initial-segment projections and truth in a filter meeting every ground dense set.
The order uses stronger conditions on the left. -/

set_option autoImplicit false
set_option warningAsError true
namespace IU16410.ZFCModel.Bank13B2
open IU16410.ZFCModel
universe u
variable {M : ZFCModel.{u}}


variable {P L a Q i U : M.obj} {G : M.obj → Prop}

def Cut (M : ZFCModel.{u}) (P a Q : M.obj) :=
  ∀ p, M.mem p Q ↔ M.mem p P ∧ early M p a

theorem cut_exists (M : ZFCModel.{u}) (P a : M.obj) : ∃ Q, Cut M P a Q := by
  obtain ⟨Q,hQ⟩ := M.cut P (M.env a)
    (fun s => early M (s 0) (s 1)) (by unfold early support; int16410)
  exact ⟨Q,hQ⟩

def Prefix (M : ZFCModel.{u}) (p a q : M.obj) :=
  ∀ t, M.mem t q ↔ M.mem t p ∧ ∃ x v, t = M.ordered x v ∧ M.mem x a

theorem prefix_exists (M : ZFCModel.{u}) (p a : M.obj) : ∃ q, Prefix M p a q := by
  obtain ⟨q,hq⟩ := M.cut p (M.env a)
    (fun s => ∃ x v, s 0 = M.ordered x v ∧ M.mem x (s 1)) (by int16410)
  exact ⟨q,hq⟩

theorem prefix_early {p q : M.obj} (pr : Prefix M p a q) : early M q a := by
  rintro x ⟨v,hv⟩
  obtain ⟨_,z,w,e,t⟩ := (pr _).mp hv
  exact (ordered_inj (M := M) e).1.symm ▸ t

/-- Local laws for restriction and adjoining a stronger beginning to a tail.
These concern only individual conditions; neither genericity nor any name
bounds are part of them. -/
structure Projections (M : ZFCModel.{u}) (P L : M.obj) : Prop where
  restrict : ∀ a, M.mem a M.omegaTwo → ∀ p q, M.mem p P → Prefix M p a q →
    M.mem q P ∧ M.atPair L p q ∧
    (∀ z, M.mem z P → early M z a → M.atPair L p z → M.atPair L q z) ∧
    (∀ z, M.mem z P → early M z a → M.atPair L z q → common M P L p z)

def DenseOn (M : ZFCModel.{u}) (P L D : M.obj) :=
  M.sub D P ∧ ∀ p, M.mem p P → ∃ q, M.mem q D ∧ M.atPair L q p

structure Meets (M : ZFCModel.{u}) (P L : M.obj) (G : M.obj → Prop) : Prop where
  inside : ∀ p, G p → M.mem p P
  inhabited : ∃ p, G p
  weak : ∀ p q, G p → M.mem q P → M.atPair L p q → G q
  directed : ∀ p q, G p → G q → ∃ r, G r ∧ M.atPair L r p ∧ M.atPair L r q
  meets : ∀ D, DenseOn M P L D → ∃ p, M.mem p D ∧ G p

theorem project (hp : Projections M P L) (ha : M.mem a M.omegaTwo)
    (hq : Cut M P a Q) (hg : Meets M P L G) : Meets M Q L (fun p => G p ∧ M.mem p Q) := by
  refine ⟨fun _ h => h.2,?_,?_,?_,?_⟩
  · obtain ⟨p,t⟩ := hg.inhabited
    obtain ⟨q,b⟩ := prefix_exists M p a
    obtain ⟨e,s,_⟩ := hp.restrict _ ha _ _ (hg.inside _ t) b
    exact ⟨q,hg.weak _ _ t e s,(hq _).mpr ⟨e,prefix_early b⟩⟩
  · exact fun _ _ t e s => ⟨hg.weak _ _ t.1 ((hq _).mp e).1 s,e⟩
  · rintro x y ⟨gx,mx⟩ ⟨gy,my⟩
    obtain ⟨p,t,u,v⟩ := hg.directed _ _ gx gy
    obtain ⟨q,b⟩ := prefix_exists M p a
    obtain ⟨e,s,w,_⟩ := hp.restrict _ ha _ _ (hg.inside _ t) b
    obtain ⟨xx,ex⟩ := (hq _).mp mx
    obtain ⟨yy,ey⟩ := (hq _).mp my
    exact ⟨q,⟨hg.weak _ _ t e s,(hq _).mpr ⟨e,prefix_early b⟩⟩,w _ xx ex u,w _ yy ey v⟩
  · intro D hd
    obtain ⟨T,hT⟩ := M.cut P (push D (M.env L))
      (fun s => ∃ q, M.mem q (s 1) ∧ M.atPair (s 2) (s 0) q) (by int16410)
    change ∀ p, M.mem p T ↔ M.mem p P ∧ ∃ q, M.mem q D ∧ M.atPair L p q at hT
    have dense : DenseOn M P L T := by
      refine ⟨fun _ h => ((hT _).mp h).1,?_⟩
      intro p t
      obtain ⟨q,b⟩ := prefix_exists M p a
      obtain ⟨e,_,_,tail⟩ := hp.restrict _ ha _ _ t b
      obtain ⟨z,zd,zu⟩ := hd.2 _ ((hq _).mpr ⟨e,prefix_early b⟩)
      obtain ⟨zp,ze⟩ := (hq _).mp (hd.1 _ zd)
      obtain ⟨r,hr,rp,rz⟩ := tail _ zp ze zu
      exact ⟨r,(hT _).mpr ⟨hr,z,zd,rz⟩,rp⟩
    obtain ⟨p,t,g⟩ := hg.meets _ dense
    obtain ⟨_,q,e,s⟩ := (hT _).mp t
    exact ⟨q,e,hg.weak _ _ g ((hq _).mp (hd.1 _ e)).1 s,hd.1 _ e⟩

def read (M : ZFCModel.{u}) (G : M.obj → Prop) (a i : M.obj) :=
  ∃ p, G p ∧ M.atPair a i p

theorem agrees (ho : OrderOn M P L) (hg : Meets M P L G) (ht : thin M P L a i U) :
    read M G a i ↔ ∃ p, G p ∧ M.mem p U := by
  constructor
  · rintro ⟨p,gp,ip⟩
    obtain ⟨D,hD⟩ := M.cut P (push P (push L (push p (M.env U))))
      (fun s => ¬common M (s 1) (s 2) (s 0) (s 3) ∨
        ∃ x, M.mem x (s 4) ∧ M.atPair (s 2) (s 0) x) (by unfold common; int16410)
    change ∀ r, M.mem r D ↔ M.mem r P ∧ (¬common M P L r p ∨
      ∃ x, M.mem x U ∧ M.atPair L r x) at hD
    have dense : DenseOn M P L D := by
      refine ⟨fun _ h => ((hD _).mp h).1,?_⟩
      intro r hr
      by_cases e : common M P L r p
      · obtain ⟨s,hs,sr,sp⟩ := e
        obtain ⟨x,hx,t,tt,tx,ts⟩ := ht.2.2 s ⟨hs,p,hg.inside _ gp,ip,sp⟩
        exact ⟨t,(hD _).mpr ⟨tt,.inr ⟨x,hx,tx⟩⟩,ho.transitive _ _ _ tt hs hr ts sr⟩
      · exact ⟨r,(hD _).mpr ⟨hr,.inl e⟩,ho.refl _ hr⟩
    obtain ⟨r,d,g⟩ := hg.meets D dense
    obtain ⟨s,h,u,v⟩ := hg.directed _ _ g gp
    obtain ⟨x,hx,t⟩ := ((hD _).mp d).2.resolve_left
      (fun n => n ⟨s,hg.inside _ h,u,v⟩)
    exact ⟨x,hg.weak _ _ g (ht.1 x hx).1 t,hx⟩
  · rintro ⟨x,g,h⟩
    obtain ⟨_,p,u,e,t⟩ := ht.1 _ h
    exact ⟨p,hg.weak _ _ g u t,e⟩

end IU16410.ZFCModel.Bank13B2
