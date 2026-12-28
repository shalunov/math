import RelayInternalRelQuotientNative

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 8000000

open IU16410 IU16410.ZFCModel IU13B1.Large

namespace IU13B2.Dyadic.InternalTree.Loom

variable {V : ZFCModel.{0}}

def StageLE (V : ZFCModel.{0}) (i j : V.obj) := i = j ∨ V.mem i j
def StageArrow (V : ZFCModel.{0}) (J i j f : V.obj) :=
  ∃ p, p = V.ordered i j ∧ V.atPair J p f

structure ActualElementaryDiagram (V : ZFCModel.{0}) (L J : V.obj) : Prop where
  ranks : ∀ i, V.mem i V.omega → V.isTrans (V.app L i)
  arrow : ∀ i k, V.mem i V.omega → V.mem k V.omega → StageLE V i k → ∃ f, StageArrow V J i k f
  admissible : ∀ i k f, V.mem i V.omega → V.mem k V.omega → StageLE V i k →
    StageArrow V J i k f → Elementary V (V.app L i) (V.app L k) f
  unique : ∀ i k f g, StageArrow V J i k f → StageArrow V J i k g → f = g
  cocycle : ∀ i k l f g h, V.mem i V.omega → V.mem k V.omega → V.mem l V.omega →
    StageLE V i k → StageLE V k l → StageArrow V J i k f → StageArrow V J k l g → StageArrow V J i l h →
    ∀ x, V.mem x (V.app L i) → V.app h x = V.app g (V.app f x)

theorem stageLE_trans {i k l : V.obj} (lw : V.mem l V.omega)
    (ik : StageLE V i k) (kl : StageLE V k l) : StageLE V i l := by
  rcases ik with rfl|ik
  · exact kl
  rcases kl with rfl|kl
  · exact .inr ik
  exact .inr ((ord_mem V.omega_ord lw).1 _ kl _ ik)

theorem stages_have_join {i k : V.obj} (iw : V.mem i V.omega) (kw : V.mem k V.omega) :
    ∃ l, V.mem l V.omega ∧ StageLE V i l ∧ StageLE V k l := by
  rcases V.omega_ord.2.2 _ _ iw kw with rfl|lt|lt
  · exact ⟨i,iw,.inl rfl,.inl rfl⟩
  · exact ⟨k,kw,.inr lt,.inl rfl⟩
  · exact ⟨i,iw,.inl rfl,.inr lt⟩

def LimitTest (V : ZFCModel.{0}) (same : Bool) (x y : V.obj) :=
  if same then x = y else V.mem x y

def EventAt (V : ZFCModel.{0}) (_L J : V.obj) (same : Bool) (i x k y m : V.obj) :=
  V.mem m V.omega ∧ StageLE V i m ∧ StageLE V k m ∧
  ∃ f g u v, StageArrow V J i m f ∧ StageArrow V J k m g ∧
    V.atPair f x u ∧ V.atPair g y v ∧ LimitTest V same u v

/-- Independence of a particular common later stage, at the genuine
original membership/equality tests. Same model, same embedded maps. -/
theorem directed_event_advance {L J i x k y m l : V.obj} {same : Bool}
    (d : ActualElementaryDiagram V L J)
    (iw : V.mem i V.omega) (kw : V.mem k V.omega)
    (xm : V.mem x (V.app L i)) (ym : V.mem y (V.app L k))
    (mw : V.mem m V.omega) (lw : V.mem l V.omega)
    (im : StageLE V i m) (km : StageLE V k m) (ml : StageLE V m l) :
    EventAt V L J same i x k y m ↔ EventAt V L J same i x k y l := by
  have il := stageLE_trans lw im ml
  have kl := stageLE_trans lw km ml
  obtain ⟨a,aa⟩ := d.arrow _ _ iw mw im
  obtain ⟨b,bb⟩ := d.arrow _ _ kw mw km
  obtain ⟨r,rr⟩ := d.arrow _ _ mw lw ml
  obtain ⟨p,pp⟩ := d.arrow _ _ iw lw il
  obtain ⟨q,qq⟩ := d.arrow _ _ kw lw kl
  have ae := d.admissible _ _ _ iw mw im aa
  have be := d.admissible _ _ _ kw mw km bb
  have re := d.admissible _ _ _ mw lw ml rr
  have pe := d.admissible _ _ _ iw lw il pp
  have qe := d.admissible _ _ _ kw lw kl qq
  have co₁ := d.cocycle _ _ _ _ _ _ iw mw lw im ml aa rr pp _ xm
  have co₂ := d.cocycle _ _ _ _ _ _ kw mw lw km ml bb rr qq _ ym
  have eqt : LimitTest V same (V.app p x) (V.app q y) ↔
      LimitTest V same (V.app a x) (V.app b y) := by
    rw [co₁,co₂]
    cases same
    · exact re.mem_iff (ae.1.2 _ xm).1 (be.1.2 _ ym).1
    · exact ⟨re.2.1 _ _ (ae.1.2 _ xm).1 (be.1.2 _ ym).1,congrArg (V.app r)⟩
  constructor
  · rintro ⟨_,_,_,f,g,u,v,ff,gg,fu,gv,test⟩
    have f_eq := d.unique _ _ _ _ ff aa
    have g_eq := d.unique _ _ _ _ gg bb
    subst f g
    have au := map_at ae.1 fu
    have bv := map_at be.1 gv
    refine ⟨lw,il,kl,p,q,_,_,pp,qq,(pe.1.2 _ xm).2,(qe.1.2 _ ym).2,?_⟩
    exact eqt.mpr (au.symm ▸ (bv.symm ▸ test))
  · rintro ⟨_,_,_,f,g,u,v,ff,gg,fu,gv,test⟩
    have f_eq := d.unique _ _ _ _ ff pp
    have g_eq := d.unique _ _ _ _ gg qq
    subst f g
    have au := map_at pe.1 fu
    have bv := map_at qe.1 gv
    refine ⟨mw,im,km,a,b,_,_,aa,bb,(ae.1.2 _ xm).2,(be.1.2 _ ym).2,?_⟩
    exact eqt.mp (au.symm ▸ (bv.symm ▸ test))

end IU13B2.Dyadic.InternalTree.Loom
