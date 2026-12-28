import TreeChecks
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3000000
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU16410.CohenRealization
namespace IU13B2.Dyadic.InternalTree
variable {V : ZFCModel.{0}} {X Y U A B C₀ H K T S a b c f g i j k χ x y z : V.obj}
variable {E F R L P N D₀ Q p q r d s t u v w n m l : V.obj}

variable {W : Stock V} {J B₀ : V.obj}

theorem to_panel (e : Fragment.Defeat V V.omega (C V) W.Q a B₀ s J L) :
    V.mem s W.stems ∧ Stem V V.omega (C V) s ∧ ∃ m u v, Panel V a B₀ s m u v := by
  obtain ⟨⟨_,q,rfl⟩,g,k,c⟩ := e
  obtain ⟨hs,hj,o⟩ := (stock_pair W _ _).mp q
  obtain ⟨sub,m,n,f,b,j,l⟩ := (W.handsets _).mp hj
  obtain ⟨u,i,y,z,_⟩ := inverse b j l
  obtain ⟨r,w⟩ := V.relate m (C V) (push u (V.env L))
    (fun a => ∃ x, V.atPair (a 2) (a 0) x ∧ V.atPair (a 3) x (a 1)) (by int16410)
  change V.Rel m (C V) r (fun h t => ∃ x, V.atPair u h x ∧ V.atPair L x t) at w
  obtain ⟨v,d,p⟩ := select w (by
    intro j a
    have g' := g.2 _ (i.2 _ a).1
    exact ⟨_,g'.1,_,(i.2 _ a).2,g'.2⟩)
  have pair (j) (h : V.mem j m) : V.atPair L (V.app u j) (V.app v j) := by
    obtain ⟨x,x',b'⟩ := p _ h
    rwa [map_at i x']
  have u₀ : V.Map u m (C V) :=
    ⟨i.1,fun _ a => ⟨sub _ (i.2 _ a).1,(i.2 _ a).2⟩⟩
  refine ⟨hs,o,m,u,v,n,u₀,d,(distinct_map u₀).mpr y,?_,?_⟩
  · intro j x t h e p
    have eq := map_at i e
    subst x
    have r := (map_at g (pair j h)).symm.trans (map_at g (k _ (i.2 _ h).1 _ p))
    exact r ▸ (d.2 j h).2
  rintro t K _ h rfl
  have neg := c _ _ _ h rfl
  refine ⟨fun w => neg (.inl w),?_⟩
  intro w
  by_contra no
  apply neg
  refine .inr ⟨w,refl _,?_⟩
  intro x a
  obtain ⟨j,mj,rfl⟩ := z x a
  exact ⟨_,(d.2 _ mj).1,pair j mj,Classical.byContradiction fun bad =>
    no ⟨_,_,_,mj,(i.2 _ mj).2,(d.2 _ mj).2,bad⟩⟩

def Projects (V : ZFCModel.{0}) (m u v J L : V.obj) :=
  (∀ x, V.mem x J ↔ ∃ i, V.mem i m ∧ V.atPair u i x) ∧
  (∀ z, V.mem z L → ∃ x y, z = V.ordered x y) ∧
  (∀ x y, V.atPair L x y ↔ ∃ i, V.mem i m ∧ V.atPair u i x ∧ V.atPair v i y)

theorem project (p : V.Map u m (C V)) (q : V.Map v m (C V)) :
    ∃ J L, Projects V m u v J L := by
  obtain ⟨J,j⟩ := V.cut (C V) (push m (V.env u))
    (fun a => ∃ i, V.mem i (a 1) ∧ V.atPair (a 2) i (a 0)) (by int16410)
  have a (x) : V.mem x J ↔ ∃ i, V.mem i m ∧ V.atPair u i x := by
    rw [j]
    refine ⟨And.right,fun w => ⟨?_,w⟩⟩
    obtain ⟨_,_,e⟩ := w
    exact (pair_domain p e).2
  obtain ⟨L,l⟩ := V.relate J (C V) (push m (push u (V.env v)))
    (fun a => ∃ i, V.mem i (a 2) ∧ V.atPair (a 3) i (a 0) ∧ V.atPair (a 4) i (a 1)) (by int16410)
  refine ⟨J,L,a,?_,?_⟩
  · intro z h
    obtain ⟨_,_,_,_,e⟩ := l.1 _ h
    exact ⟨_,_,e⟩
  intro x y
  constructor
  · intro e
    obtain ⟨_,_,b,c,r⟩ := l.1 _ e
    obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) r
    exact (l.2 _ _ b c).mp e
  rintro ⟨i,c,b,d⟩
  exact (l.2 _ _ ((a _).mpr ⟨_,c,b⟩) (pair_domain q d).2).mpr ⟨i,c,b,d⟩

end IU13B2.Dyadic.InternalTree
