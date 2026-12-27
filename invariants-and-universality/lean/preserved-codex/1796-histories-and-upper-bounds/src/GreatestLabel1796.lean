import ProductHistories1796

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 24000000
set_option maxRecDepth 8000

namespace IU1796.History
open IU16410 IU16410.ZFCModel IU16410.SINMetric IU16411 IU1796.Ground Classical
variable {M : ZFCModel.{0}} {X k : M.obj}

variable {N X' F S z i r f A w : M.obj}

def MaxLevel (M : ZFCModel.{0}) (S i : M.obj) :=
  ∀ y j T, M.mem y S → y = M.ordered j T → M.mem j (M.succ i)

theorem greatest_label (h : Alphabet M X F N) (fin : FiniteSet M S)
    (sub : M.sub S N) (ne : S ≠ M.empty) :
    ∃ z i r f, M.mem z S ∧ M.mem i M.K ∧ M.Map r M.K X ∧ Naming M F N r f ∧
      M.app f i = z ∧ MaxLevel M S i := by
  obtain ⟨D,d⟩ := M.relate S S (M.env S)
    (fun s => ∃ i j T U, s 0 = M.ordered j T ∧ s 1 = M.ordered i U ∧
      (M.mem j i ∨ j = i)) (by sets16410)
  change M.Rel S S D (fun y z => ∃ i j T U, y = M.ordered j T ∧ z = M.ordered i U ∧
    (M.mem j i ∨ j = i)) at d
  have lev (z) (hz : M.mem z S) : ∃ i T, M.mem i M.K ∧ z = M.ordered i T := by
    obtain ⟨_,i,_,hi,T,e,_⟩ := (h _).mp (sub _ hz)
    exact ⟨i,T,hi,e⟩
  obtain ⟨x,hx,_⟩ := M.laws.foundation S ne
  obtain ⟨u,hu,up⟩ := finite_tests fin d ⟨x,hx⟩ (by
    intro y v hy hv
    obtain ⟨j,T,hj,rfl⟩ := lev _ hy
    obtain ⟨i,U,hi,rfl⟩ := lev _ hv
    rcases M.laws.K_spec.1.1.1.2.2 _ _ hj hi with rfl|ji|ij
    · exact ⟨_,hv,⟨_,_,_,_,rfl,rfl,.inr rfl⟩,fun _ _ p => p⟩
    · exact ⟨_,hv,⟨_,_,_,_,rfl,rfl,.inl ji⟩,fun _ _ p => p⟩
    · refine ⟨_,hy,⟨_,_,_,_,rfl,rfl,.inr rfl⟩,?_⟩
      rintro _ _ ⟨a,b,_,_,rfl,e,t⟩
      obtain ⟨rfl,rfl⟩ := ordered_inj e
      exact ⟨_,_,_,_,rfl,rfl,.inl (t.elim
        (M.laws.K_spec.1.1.1.2.1 _ hj _ ij _) (fun q => q.symm ▸ ij))⟩)
  obtain ⟨r,i,m,hi,l⟩ := (h _).mp (sub _ hu)
  obtain ⟨f,n⟩ := h.name m
  refine ⟨u,i,r,f,hu,hi,m,n,(n.2 _ hi).unique l,?_⟩
  obtain ⟨T,rfl,_⟩ := l
  rintro _ j U hy rfl
  obtain ⟨a,b,_,_,p,q,t⟩ := up _ hy
  obtain ⟨rfl,rfl⟩ := ordered_inj p
  obtain ⟨rfl,rfl⟩ := ordered_inj q
  exact (M.mem_succ _ _).mpr t

def Spot (M : ZFCModel.{0}) (S w f j t : M.obj) :=
  ∃ y, M.mem y S ∧ M.atPair f t y ∧ M.atPair w y j

theorem MaxLevel.low {j t : M.obj} (h : MaxLevel M S i) (n : Naming M F N r f)
    (p : Spot M S w f j t) : M.mem t (M.succ i) := by
  obtain ⟨y,hy,e,_⟩ := p
  obtain ⟨T,b,_⟩ := n.2 _ (pair_domain n.1 e).1
  exact h _ _ _ hy ((map_at n.1 e).symm.trans b)

theorem Spot.unique {j t v : M.obj} (n : Naming M F N r f) (mw : M.Map w A M.omega) (inj : M.InjOn w A)
    (s : M.sub S A) (u : Spot M S w f j t) (b : Spot M S w f j v) : t = v := by
  obtain ⟨x,hx,p,q⟩ := u
  obtain ⟨y,hy,c,d⟩ := b
  have ee : x = y := by
    apply inj _ _ (s _ hx) (s _ hy)
    exact (map_at mw q).trans (map_at mw d).symm
  subst y
  exact n.inj _ _ (pair_domain n.1 p).1 (pair_domain n.1 c).1
    ((map_at n.1 p).trans (map_at n.1 c).symm)

theorem Spot.migrate {q g j t : M.obj} (p : Spot M S w f j t)
    (nf : Naming M F N r f) (ng : Naming M F N q g)
    (hi : M.mem i M.K) (e : M.app f i = M.app g i) (h : MaxLevel M S i) :
    Spot M S w g j t := by
  obtain ht := h.low nf p
  obtain ⟨y,hy,b,c⟩ := p
  have k := (pair_domain nf.1 b).1
  have l := (nf.2 _ hi).prefix (e.symm ▸ ng.2 _ hi :
    Label M M.omega F q i (M.app f i)) hi ht (nf.2 _ k)
  have eq := l.unique (ng.2 _ k)
  exact ⟨y,hy,(eq.symm.trans (map_at nf.1 b)) ▸ (ng.1.2 _ k).2,c⟩

end IU1796.History
