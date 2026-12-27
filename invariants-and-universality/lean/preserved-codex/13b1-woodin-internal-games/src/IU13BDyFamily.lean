import IU13BDyChord

/-! Choose a single internal family of interpolants indexed by pairs of endpoints. -/
namespace IU13B.ModelBT.Line.Dyad
open IU16410 IU16410.ZFCModel IU13B.ModelBT.Line.Lz IU13B.ModelBT.Line.Intervals IU13B.ModelBT.Wadge
universe u
variable {M : ZFCModel.{u}} {L : Line M} {a b c d p q x y i j k F J R u v I t r T B D f g : M.obj}
variable {K W A C H P Q V U E Y Z : M.obj}

def Around (M : ZFCModel.{u}) (o f : M.obj) :=
  ∀ x y p q, M.atPair f x y → M.atPair o p y → M.atPair o y q →
    ∃ a b, M.atPair o a x ∧ M.atPair o x b ∧
      ∀ z v, M.atPair f z v → M.atPair o a z → M.atPair o z b →
        M.atPair o p v ∧ M.atPair o v q

theorem dAround (M : ZFCModel.{u}) (o f : Nat) :
    M.D (fun a => Around M (a o) (a f)) := by unfold Around; int16410

def Span (M : ZFCModel.{u}) (o f h z : M.obj) :=
  ∃ a b p q, z = M.ordered a b ∧ M.atPair f a p ∧ M.atPair f b q ∧
    M.atPair h a p ∧ M.atPair h b q ∧ Around M o h ∧
    ∀ x y, M.atPair h x y → M.atPair o a x → M.atPair o x b →
      (((p = y ∨ M.atPair o p y) ∧ (y = q ∨ M.atPair o y q)) ∨
       ((q = y ∨ M.atPair o q y) ∧ (y = p ∨ M.atPair o y p)))

theorem around_iff (m : M.Map f L.X L.X) : Around M L.order f ↔ Regular L L.X f := by
  constructor
  · intro h x mx p q hp hq
    obtain ⟨a,b,a',b',k⟩ := h _ _ _ _ (m.2 _ mx).2 hp hq
    exact ⟨a,b,a',b',fun z mz u' v' => k _ _ (m.2 _ mz).2 u' v'⟩
  · intro h x y p q e
    rw [←map_at m e]
    intro hp hq
    obtain ⟨a,b,a',b',k⟩ := h _ (pair_domain m e).1 _ _ hp hq
    refine ⟨a,b,a',b',?_⟩
    intro z v e'
    rw [←map_at m e']
    exact k _ (pair_domain m e').1

def Family (L : Line M) (K f H : M.obj) :=
  ∀ a b, M.mem a K → M.mem b K → L.lt a b →
    (∃ h, TableAt M H a b h) ∧
    ∀ h, TableAt M H a b h → Chord L a b (M.app f a) (M.app f b) h

theorem family (l : L.Valid) (m : M.Map f K I) (s : M.sub I L.X) :
    ∃ H J A, M.Map H J A ∧ Family L K f H := by
  obtain ⟨J,j'⟩ := M.cut L.order (M.env K)
    (fun t => ∃ a b, t 0 = M.ordered a b ∧ M.mem a (t 1) ∧ M.mem b (t 1)) (by int16410)
  change ∀ z, M.mem z J ↔ M.mem z L.order ∧ ∃ a b, z = M.ordered a b ∧ M.mem a K ∧ M.mem b K at j'
  obtain ⟨A,d⟩ := M.map_space L.X L.X
  obtain ⟨R,h⟩ := M.relate J A (push L.order (M.env f))
    (fun t => Span M (t 2) (t 3) (t 1) (t 0)) (by
      unfold Span
      repeat first | apply dAround | apply D.equal | apply D.atPair | apply D.orderedEq |
        apply D.both | apply D.either | apply D.some | apply D.every | apply D.imp)
  change M.Rel J A R (fun z h => Span M L.order f h z) at h
  obtain ⟨H,mh,e⟩ := select h fun z hz => by
    obtain ⟨o,a,b,rfl,ak,bk⟩ := (j' _).mp hz
    have ab : L.lt a b := o
    obtain ⟨p',q'⟩ := less l ab
    obtain ⟨g,n,k,x',y',w⟩ := chord l ab (s _ (m.2 _ ak).1) (s _ (m.2 _ bk).1)
    refine ⟨g,(d _).mpr n,a,b,_,_,rfl,(m.2 _ ak).2,(m.2 _ bk).2,
      x' ▸ (n.2 _ p').2,y' ▸ (n.2 _ q').2,(around_iff n).mpr k,?_⟩
    intro x y i
    rw [←map_at n i]
    exact w x
  refine ⟨H,J,A,mh,?_⟩
  intro a b ak bk ab
  have z := (j' (M.ordered a b)).mpr ⟨ab,a,b,rfl,ak,bk⟩
  refine ⟨⟨_,_,rfl,(mh.2 _ z).2⟩,?_⟩
  rintro g ⟨_,rfl,i⟩
  obtain ⟨a',b',p,q,w,x',y',a'',b'',u',v'⟩ := e _ z
  obtain ⟨rfl,rfl⟩ := ordered_inj (M := M) w
  have n := (d _).mp (mh.2 _ z).1
  rw [←map_at mh i,map_at m x',map_at m y']
  exact ⟨n,(around_iff n).mp u',map_at n a'',map_at n b'',fun x ax xb =>
    v' x _ (n.2 _ (less l ax).2).2 ax xb⟩

end IU13B.ModelBT.Line.Dyad
