import LabelCodes1796

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 24000000
set_option maxRecDepth 8000

namespace IU1796.Lower
open IU16410 IU16410.ZFCModel IU16410.SINMetric IU16411 IU1796.Ground IU1796.History Classical
variable {M : ZFCModel.{0}} {X k : M.obj}

variable {B L C S V j X A P t n c l f : M.obj}

theorem Alphabet.read_digit (a : Alphabet M B S L C j) (v : M.mem V B)
    (mt : M.Map t n M.K) (mc : M.Map c n M.K)
    (h : ∀ i, M.mem i n → ∃ y, M.Map y M.omega M.K ∧
      HasCode M j V y (M.app t i) ∧ M.app y k = M.app c i)
    (hk : M.mem k M.omega) :
    Digit M j V t k ↔ M.mem c V := by
  constructor
  · rintro ⟨u,hu,g⟩
    obtain ⟨m,_,mu⟩ := (a.rows _).mp ((M.laws.power_spec _ _).mp (a.tests _ v) _ hu)
    have mn : m = n := by
      apply M.laws.ext
      intro i
      constructor
      · intro e
        obtain ⟨_,_,p,_⟩ := (g _ _).mp (mu.2 _ e).2
        exact (pair_domain mt p).1
      intro e
      obtain ⟨y,my,d,_⟩ := h i e
      exact (pair_domain mu ((g _ _).mpr ⟨_,_,(mt.2 _ e).2,d,(my.2 _ hk).2⟩)).1
    subst m
    have e := map_unique mu mc (fun i hi => by
      obtain ⟨y,my,d,w⟩ := h _ hi
      exact (map_at mu ((g _ _).mpr ⟨_,_,(mt.2 _ hi).2,d,(my.2 _ hk).2⟩)).trans w)
    exact e ▸ hu
  intro hc
  refine ⟨c,hc,?_⟩
  intro i x
  constructor
  · intro e
    have hi := (pair_domain mc e).1
    obtain ⟨y,my,d,w⟩ := h i hi
    rw [map_at mc e] at w
    exact ⟨_,_,(mt.2 _ hi).2,d,w ▸ (my.2 _ hk).2⟩
  rintro ⟨b,y,r,q,p⟩
  have hi := (pair_domain mt r).1
  obtain ⟨z,mz,d,w⟩ := h _ hi
  rw [map_at mt r] at d
  obtain rfl := (a.unique_read d q).2
  have e := w.symm.trans (map_at mz p)
  exact e ▸ (mc.2 _ hi).2

theorem matrix_row (p : M.Product M.K M.omega P) (m : M.Map X P A)
    {x : M.obj} (hx : M.mem x M.K) :
    ∃ d, M.Map d M.omega A ∧ ∀ k, M.mem k M.omega → M.app d k = joinVal M X x k := by
  obtain ⟨r,h⟩ := M.relate M.omega A (push x (M.env X))
    (fun s => ∃ u, u = M.ordered (s 2) (s 0) ∧ M.atPair (s 3) u (s 1)) (by sets16410)
  change M.Rel M.omega A r (fun k y => ∃ u, u = M.ordered x k ∧ M.atPair X u y) at h
  obtain ⟨d,u,w⟩ := ZFCModel.select h (fun _ hk =>
    ⟨_,(m.2 _ (prod_hit p hx hk)).1,_,rfl,(m.2 _ (prod_hit p hx hk)).2⟩)
  refine ⟨_,u,?_⟩
  intro k hk
  obtain ⟨_,rfl,q⟩ := w _ hk
  exact (map_at m q).symm

theorem Alphabet.labels (a : Alphabet M B S L C j) (v : M.mem V B)
    (p : M.Product M.K M.omega P) (m : M.Map X P A) (b : M.Map f A M.K) :
    ∃ g, M.Map g M.K M.K ∧ ∀ x, M.mem x M.K →
      ∃ y, M.Map y M.omega M.K ∧ HasCode M j V y (M.app g x) ∧
        ∀ k, M.mem k M.omega → M.app y k = M.app f (joinVal M X x k) := by
  obtain ⟨r,h⟩ := M.relate M.K M.K (push M.omega (push M.K (push j
    (push V (push f (M.env X))))))
    (fun s => ∃ y, M.Map y (s 2) (s 3) ∧ HasCode M (s 4) (s 5) y (s 1) ∧
      ∀ k i z u, M.mem k (s 2) → i = M.ordered (s 0) k → M.atPair (s 7) i z →
        M.atPair (s 6) z u → M.atPair y k u) (by unfold HasCode; sets16410)
  change M.Rel M.K M.K r (fun x b => ∃ y, M.Map y M.omega M.K ∧ HasCode M j V y b ∧
    ∀ k i z u, M.mem k M.omega → i = M.ordered x k → M.atPair X i z →
      M.atPair f z u → M.atPair y k u) at h
  obtain ⟨g,u,w⟩ := ZFCModel.select h (fun x hx => by
    obtain ⟨d,md,q⟩ := matrix_row p m hx
    obtain ⟨y,my,e⟩ := precompose md b
    have t := a.code.2 _ (prod_hit a.pairs v ((a.sequences _).mpr my))
    refine ⟨_,t.1,_,my,⟨_,rfl,t.2⟩,?_⟩
    rintro k i z u hk rfl hX hf
    have r := e k hk
    rw [q _ hk,joinVal,map_at m hX,map_at b hf] at r
    exact r ▸ (my.2 _ hk).2)
  refine ⟨_,u,?_⟩
  intro x hx
  obtain ⟨y,my,q,d⟩ := w x hx
  exact ⟨_,my,q,fun _ hk =>
    let t := m.2 _ (prod_hit p hx hk)
    map_at my (d _ _ _ _ hk rfl t.2 (b.2 _ t.1).2)⟩

end IU1796.Lower
