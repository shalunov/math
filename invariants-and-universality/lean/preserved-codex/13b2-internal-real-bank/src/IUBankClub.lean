import IUBankUniform
/-! Closure points of a ground function, meeting any prescribed internal club. -/

set_option autoImplicit false
set_option warningAsError true
namespace IU16410.ZFCModel.Bank13B2
open IU16410.ZFCModel
universe u
variable {M : ZFCModel.{u}}


variable {B C X : M.obj}

def unbounded (M : ZFCModel.{u}) (C : M.obj) :=
  ∀ x, M.mem x M.omegaTwo → ∃ y, M.mem y C ∧ M.mem x y

def accum (M : ZFCModel.{u}) (C a : M.obj) :=
  (∃ z, M.mem z a) ∧ ∀ x, M.mem x a → ∃ y, M.mem y C ∧ M.mem y a ∧ M.mem x y

structure Club (M : ZFCModel.{u}) (C : M.obj) : Prop where
  sub : M.sub C M.omegaTwo
  unb : unbounded M C
  closed : ∀ a, M.mem a M.omegaTwo → accum M C a → M.mem a C

def closedUnder (M : ZFCModel.{u}) (B x : M.obj) :=
  ∀ i j, M.mem i x → M.atPair B i j → M.mem j x

theorem next_steps (hc : Club M C) (hb : M.Map B M.omegaTwo M.omegaTwo) :
    ∃ f, M.Map f M.omegaTwo M.omegaTwo ∧
      ∀ x, M.mem x M.omegaTwo → M.mem (M.app f x) C ∧ M.mem x (M.app f x) ∧
        ∀ i j, M.mem i x → M.atPair B i j → M.mem j (M.app f x) := by
  obtain ⟨R,hR⟩ := M.relate M.omegaTwo M.omegaTwo (push C (M.env B))
    (fun s => M.mem (s 1) (s 2) ∧ M.mem (s 0) (s 1) ∧
      ∀ i j, M.mem i (s 0) → M.atPair (s 3) i j → M.mem j (s 1)) (by int16410)
  change M.Rel M.omegaTwo M.omegaTwo R (fun x y => M.mem y C ∧ M.mem x y ∧
    ∀ i j, M.mem i x → M.atPair B i j → M.mem j y) at hR
  apply select hR
  intro x hx
  have o := M.laws.omegaTwo_spec.1.1
  obtain ⟨s,hs⟩ := M.relate x M.omegaTwo (M.env B)
    (fun u => M.atPair (u 2) (u 0) (u 1)) (by int16410)
  change M.Rel x M.omegaTwo s (M.atPair B) at hs
  obtain ⟨g,hg,e⟩ := select hs (fun i h => ⟨_,hb.2 _ (o.1 _ hx _ h)⟩)
  obtain ⟨z,hz,hi⟩ := bounded_map (ordinal_small hx) hg
  have top : ∃ y, M.mem y C ∧ M.mem x y ∧ M.mem z y := by
    obtain ⟨a,ha,za⟩ := hc.unb z hz
    rcases o.2.2 _ _ hx hz with t|t|t
    · exact ⟨a,ha,t.symm ▸ za,za⟩
    · exact ⟨a,ha,o.2.1 _ (hc.sub _ ha) _ za _ t,za⟩
    · obtain ⟨b,hb',xb⟩ := hc.unb x hx
      exact ⟨b,hb',xb,o.2.1 _ (hc.sub _ hb') _ xb _ t⟩
  obtain ⟨y,hy,xy,zy⟩ := top
  refine ⟨y,hc.sub _ hy,hy,xy,?_⟩
  intro i j ix b
  rw [← map_at hb b,map_at hb (e i ix)]
  exact o.2.1 _ (hc.sub _ hy) _ zy _ (hi _ ix)

/-- Build a common closure point above each requested starting point.
The run is on the possibly nonstandard natural numbers of M. -/
theorem joint_unbounded (hc : Club M C) (hb : M.Map B M.omegaTwo M.omegaTwo)
    (x : M.obj) (hx : M.mem x M.omegaTwo) :
    ∃ a, M.mem a C ∧ closedUnder M B a ∧ M.mem x a := by
  have o := M.laws.omegaTwo_spec.1.1
  obtain ⟨f,hf,step⟩ := next_steps hc hb
  obtain ⟨u,hu,run⟩ := M.iterate hf hx
  obtain ⟨b,b2,bd⟩ := bounded_map (count_bound M) hu
  obtain ⟨a,ha⟩ := M.cut b (M.env u)
    (fun s => ∃ i y, M.atPair (s 1) i y ∧ M.mem (s 0) y) (by int16410)
  change ∀ z, M.mem z a ↔ M.mem z b ∧ ∃ i y, M.atPair u i y ∧ M.mem z y at ha
  have introA (i y z) (e : M.atPair u i y) (zy : M.mem z y) : M.mem z a := by
    have t := bd _ (pair_domain hu e).1
    rw [map_at hu e] at t
    exact (ha _).mpr ⟨o.2.1 _ b2 _ t _ zy,i,y,e,zy⟩
  have inside (i y) (e : M.atPair u i y) : M.mem y a :=
    introA _ _ _ (run.2 _ _ _ _ e (hf.2 _ (pair_domain hu e).2).2 rfl)
      (step _ (pair_domain hu e).2).2.1
  have a2 : M.mem a M.omegaTwo := by
    apply Classical.byContradiction
    intro no
    obtain ⟨d,hD⟩ := M.cut M.omegaTwo (M.env a)
      (fun s => ¬M.mem (s 0) (s 1)) (by int16410)
    obtain ⟨z,hz,m⟩ := M.laws.foundation d (nonempty_set
      ((hD b).mpr ⟨b2,fun e => not_self M _ ((ha _).mp e).1⟩))
    obtain ⟨z2,out⟩ := (hD z).mp hz
    have za : M.sub z a := fun i hi => Classical.byContradiction fun n =>
      m _ hi ((hD _).mpr ⟨o.1 _ z2 _ hi,n⟩)
    have az : M.sub a z := by
      intro t ht
      rcases o.2.2 _ _ (o.1 _ b2 _ ((ha _).mp ht).1) z2 with v|v|v
      · exact (out (v ▸ ht)).elim
      · exact v
      · obtain ⟨_,i,y,e,ty⟩ := (ha _).mp ht
        exact (out (introA _ _ _ e (o.2.1 _ (pair_domain hu e).2 _ ty _ v))).elim
    exact no ((M.laws.ext z a fun i => ⟨za i,az i⟩) ▸ z2)
  have xa := inside _ _ run.1
  refine ⟨a,hc.closed a a2 ⟨⟨x,xa⟩,?_⟩,?_,xa⟩
  · intro z hz
    obtain ⟨_,i,y,e,zy⟩ := (ha _).mp hz
    have y2 := (pair_domain hu e).2
    obtain ⟨v,w,_⟩ := step y y2
    exact ⟨_,v,inside _ _ (run.2 _ _ _ _ e (hf.2 _ y2).2 rfl),
      o.2.1 _ (hc.sub _ v) _ w _ zy⟩
  · intro j k hj q
    obtain ⟨_,i,y,e,jy⟩ := (ha _).mp hj
    have y2 := (pair_domain hu e).2
    exact introA _ _ _ (run.2 _ _ _ _ e (hf.2 _ y2).2 rfl) ((step y y2).2.2 _ _ jy q)

theorem joint_club (hc : Club M C) (hb : M.Map B M.omegaTwo M.omegaTwo) :
    ∃ X, Club M X ∧ M.sub X C ∧ ∀ a, M.mem a X → closedUnder M B a := by
  obtain ⟨X,hX⟩ := M.cut C (M.env B)
    (fun s => closedUnder M (s 1) (s 0)) (by unfold closedUnder; int16410)
  change ∀ x, M.mem x X ↔ M.mem x C ∧ closedUnder M B x at hX
  have sub : M.sub X C := fun _ h => ((hX _).mp h).1
  refine ⟨X,⟨fun _ h => hc.sub _ (sub _ h),?_,?_⟩,sub,fun _ h => ((hX _).mp h).2⟩
  · intro x hx
    obtain ⟨a,t,q,e⟩ := joint_unbounded hc hb x hx
    exact ⟨a,(hX _).mpr ⟨t,q⟩,e⟩
  · intro a ha e
    refine (hX _).mpr ⟨hc.closed _ ha ⟨e.1,?_⟩,?_⟩
    · intro i hi
      obtain ⟨y,hy,t⟩ := e.2 i hi
      exact ⟨y,sub _ hy,t⟩
    · intro i j hi t
      obtain ⟨y,hy,ya,iy⟩ := e.2 i hi
      exact M.laws.omegaTwo_spec.1.1.2.1 _ ha _ ya _ (((hX _).mp hy).2 i j iy t)

end IU16410.ZFCModel.Bank13B2
