import LMSWLanguage1634
import InternalSeparation16410
import Selection16410

/-! From the asymmetric binary host obstruction to failure for
real-valued square decoders, inside arbitrary membership models. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2000000
namespace IU1634.Syntax.LMSW
open IU16410 IU16410.ZFCModel
variable {V : ZFCModel.{0}} {X Z D a b e k R : V.obj}

macro "slots1634" : tactic => `(tactic|
  repeat first | apply DP.atPair | apply DP.mem | apply DP.eq | apply DP.graph | apply DP.product
               | apply DP.equi | apply DP.both | apply DP.either | apply DP.iff | apply DP.neg
               | apply DP.imp | apply DP.some | apply DP.every
               | apply DF.here | apply DF.input | apply DF.const | apply DF.ordered | apply DF.pair
               | exact (DF.here _).up
               | exact (DF.input _).up
               | exact (DF.here _).up.up
               | exact (DF.input _).up.up
               | exact (DF.here _).up.up.up
               | exact (DF.input _).up.up.up
               | exact (DF.here _).up.up.up.up
               | exact (DF.input _).up.up.up.up
               | exact (DF.here _).up.up.up.up.up
               | exact (DF.input _).up.up.up.up.up
               | exact (DF.here _).up.up.up.up.up.up
               | exact (DF.input _).up.up.up.up.up.up
               | exact (DF.here _).up.up.up.up.up.up.up
               | exact (DF.input _).up.up.up.up.up.up.up
               | exact (DF.here _).up.up.up.up.up.up.up.up
               | exact (DF.input _).up.up.up.up.up.up.up.up
               )

def pull (V : ZFCModel.{0}) (k D i j : V.obj) : Prop :=
  ∃ x y t, V.atPair k i x ∧ V.atPair k j y ∧ V.atPair D (V.ordered x y) t ∧ V.mem V.empty t

theorem pull_iff (km : V.Map k b X) (dm : V.Map D Z X) (z : Product V.toSets Z X X)
    {i j : V.obj} (hi : V.mem i b) (hj : V.mem j b) :
    pull V k D i j ↔ V.mem V.empty (V.app D (V.ordered (V.app k i) (V.app k j))) := by
  obtain ⟨hx,ix⟩ := km.2 i hi
  obtain ⟨hy,jy⟩ := km.2 j hj
  constructor
  · rintro ⟨x,y,t,u,v,w,l⟩
    rw [map_at km u,map_at km v,map_at dm w]
    exact l
  · exact fun h => ⟨_,_,_,ix,jy,(dm.2 _ ((z _).mpr ⟨_,_,hx,hy,rfl⟩)).2,h⟩

def translates (V : ZFCModel.{0}) (e R t : V.obj) :=
  ∃ x y i j, t = V.ordered x y ∧ V.atPair e x i ∧ V.atPair e y j ∧ V.atPair R i j

theorem guest (em : V.Map e X b) (x : X = V.power V.omega)
    (z : Product V.toSets Z X X) (R : V.obj) :
    ∃ H, V.Map H Z X ∧ ∀ u v, V.mem u X → V.mem v X →
      (V.mem V.empty (V.app H (V.ordered u v)) ↔ V.atPair R (V.app e u) (V.app e v)) := by
  have h0 : V.mem V.empty X := by
    rw [x]
    exact (V.laws.power_spec _ _).mpr fun i hi => (V.laws.empty_spec i hi).elim
  have h1 : V.mem V.omega X := by
    rw [x]
    exact (V.laws.power_spec _ _).mpr fun _ h => h
  obtain ⟨H,h⟩ := V.defineRel Z X (fun t w =>
    (translates V e R t ∧ w = V.omega) ∨ (¬translates V e R t ∧ w = V.empty))
    (by unfold translates; slots1634)
  have ht (t) (_ : V.mem t Z) :
      ∃ w, V.mem w X ∧ ((translates V e R t ∧ w = V.omega) ∨
        (¬translates V e R t ∧ w = V.empty)) ∧ ∀ u, V.mem u X →
        (translates V e R t ∧ u = V.omega) ∨ (¬translates V e R t ∧ u = V.empty) → u = w := by
    by_cases h : translates V e R t
    · exact ⟨_,h1,.inl ⟨h,rfl⟩,fun _ _ p => p.elim And.right (fun n => (n.1 h).elim)⟩
    · exact ⟨_,h0,.inr ⟨h,rfl⟩,fun _ _ p => p.elim (fun n => (h n.1).elim) And.right⟩
  obtain ⟨m,w⟩ := h.map ht
  refine ⟨H,m,?_⟩
  intro u v hu hv
  have ii : translates V e R (V.ordered u v) ↔ V.atPair R (V.app e u) (V.app e v) := by
    constructor
    · rintro ⟨r,s,i,j,eq,k,l,y⟩
      obtain ⟨rfl,rfl⟩ := ordered_inj (M:=V) eq
      rw [map_at em k,map_at em l]
      exact y
    · exact fun t => ⟨u,v,_,_,rfl,(em.2 _ hu).2,(em.2 _ hv).2,t⟩
  rw [← ii]
  rcases w _ ((z _).mpr ⟨_,_,hu,hv,rfl⟩) with ⟨p,eq⟩|⟨n,eq⟩
  · rw [eq]; exact ⟨fun _ => p,fun _ => V.laws.infinity.1.1⟩
  · rw [eq]; exact ⟨fun l => (V.laws.empty_spec _ l).elim,fun l => (n l).elim⟩

theorem label (sub : V.sub a b) (em : V.Map e X b) (km : V.Map k b X)
    {f : V.obj} (fm : V.Map f X X) :
    ∃ g, V.Map g a b ∧ ∀ i, V.mem i a → V.app g i = V.app e (V.app f (V.app k i)) := by
  obtain ⟨g,h⟩ := V.defineRel a b (fun i j =>
    ∃ x y, V.atPair k i x ∧ V.atPair f x y ∧ V.atPair e y j) (by slots1634)
  have t (i) (hi : V.mem i a) :
      ∃ j, V.mem j b ∧ (∃ x y, V.atPair k i x ∧ V.atPair f x y ∧ V.atPair e y j) ∧
      ∀ u, V.mem u b → (∃ x y, V.atPair k i x ∧ V.atPair f x y ∧ V.atPair e y u) → u = j := by
    obtain ⟨hx,px⟩ := km.2 i (sub i hi)
    obtain ⟨hy,py⟩ := fm.2 _ hx
    obtain ⟨hj,pj⟩ := em.2 _ hy
    refine ⟨_,hj,⟨_,_,px,py,pj⟩,?_⟩
    rintro u _ ⟨x,y,hx',hy',hu⟩
    rw [map_at km hx',map_at fm hy',map_at em hu]
  obtain ⟨mg,p⟩ := h.map t
  refine ⟨g,mg,?_⟩
  intro i hi
  obtain ⟨x,y,hx,hy,hg⟩ := p _ hi
  rw [map_at km hx,map_at fm hy,map_at em hg]

theorem obstruction_excludes (sub : V.sub a b) (eqv : V.Equinum (V.power V.omega) b)
    (obs : Obstruction V.toSets b a) :
    ¬∃ X Z D, X = V.power V.omega ∧ Product V.toSets Z X X ∧ Square V.toSets X Z D := by
  rintro ⟨X,Z,D,x,z,dm,univ⟩
  rw [← x] at eqv
  obtain ⟨e,em,inj,onto⟩ := eqv
  obtain ⟨k,km,_,_,left⟩ := inverse em inj onto
  have right (i) (hi : V.mem i b) : V.app e (V.app k i) = i := by
    obtain ⟨u,hu,rfl⟩ := onto i hi
    rw [left _ hu]
  obtain ⟨E,ee⟩ := V.defineRel b b (pull V k D) (by unfold pull; slots1634)
  obtain ⟨_,_,bad⟩ := obs
  obtain ⟨R,_,miss⟩ := bad E
  obtain ⟨H,hm,code⟩ := guest em x z R
  obtain ⟨f,g,fm,gm,represent⟩ := univ H hm
  obtain ⟨u,um,ui⟩ := label (a:=b) (fun _ h => h) em km fm
  obtain ⟨v,vm,vj⟩ := label sub em km gm
  apply miss
  refine ⟨u,v,um,vm,?_⟩
  intro i j hi hj
  have h := code _ _ (km.2 _ hi).1 (km.2 _ (sub _ hj)).1
  rw [represent _ _ (km.2 _ hi).1 (km.2 _ (sub _ hj)).1,right i hi,right j (sub j hj)] at h
  rw [ee.2 _ _ (um.2 _ hi).1 (vm.2 _ hj).1,
    pull_iff km dm z (um.2 _ hi).1 (vm.2 _ hj).1,ui i hi,vj j hj,
    left _ (fm.2 _ (km.2 _ hi).1).1,left _ (gm.2 _ (km.2 _ (sub _ hj)).1).1]
  exact h.symm

theorem negative_iff (V : ZFCModel.{0}) :
    negative V.toSets ↔ Arithmetic V.toSets ∧ Obstruction V.toSets V.omegaTwo V.omegaOne := by
  refine ⟨fun h => ⟨h.1,h.2.1⟩,fun ⟨h,o⟩ => ⟨h,o,?_⟩⟩
  obtain ⟨_,_,eqv,_⟩ := h
  exact obstruction_excludes (V.laws.omegaTwo_spec.1.1.1 _ V.laws.omegaTwo_spec.2.1) eqv o

end IU1634.Syntax.LMSW
