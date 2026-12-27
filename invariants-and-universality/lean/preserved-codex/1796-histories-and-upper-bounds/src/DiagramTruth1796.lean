import LargeSets1796

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 24000000
set_option maxRecDepth 8000

namespace IU1796.History
open IU16410 IU16410.ZFCModel IU16410.SINMetric IU16411 IU1796.Ground Classical
variable {M : ZFCModel.{0}} {X k : M.obj}

variable {V F N W U L A b r j C f : M.obj}

def FinRange (M : ZFCModel.{0}) (j : M.obj) :=
  ∃ A, FiniteSet M A ∧ M.Map j M.omega A

structure Witness (M : ZFCModel.{0}) (X V F N W U : M.obj) : Prop where
  calculus : Calculus M X V F
  alphabet : Alphabet M X F N
  space : ∀ y, M.mem y W ↔ M.Map y N X
  ultra : MaxFIP M W U
  realizes : ∀ D A, M.sub A N → FiniteSet M A → Basic M M.K M.omega X N F W A D → M.mem D U

theorem witness (cal : Calculus M X V F) (n : Alphabet M X F N)
    (ne : ∃ a, M.mem a X) : ∃ W U, Witness M X V F N W U := by
  obtain ⟨W,p⟩ := M.map_space N X
  obtain ⟨L,l⟩ := diagrams M X N F W
  have sub : M.sub L (M.power W) := by
    intro D hd
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,d⟩ := (l _).mp hd
    exact (M.laws.power_spec _ _).mpr (fun _ h => ((d _).mp h).1)
  obtain ⟨x,hx⟩ := ne
  obtain ⟨R,t⟩ := M.relate M.omega X (M.env x) (fun s => s 1 = s 2) (by sets16410)
  obtain ⟨a,m,_⟩ := ZFCModel.select t (fun _ _ => ⟨x,hx,rfl⟩)
  obtain ⟨U,u,h⟩ := maximal_fip sub (diagram_fip cal n ⟨a,(cal.space _).mpr m⟩ p l)
  exact ⟨W,U,cal,n,p,h,fun _ _ s d q => u _ ((l _).mpr ⟨_,s,d,q⟩)⟩

theorem image_finite {A B g : M.obj} (m : M.Map g A B) (a : FiniteSet M A) :
    ∃ D, M.sub D B ∧ FiniteSet M D ∧ ∀ i, M.mem i A → M.mem (M.app g i) D := by
  obtain ⟨D,d⟩ := M.cut B (M.env g) (fun s => ∃ i, M.atPair (s 1) i (s 0)) (by sets16410)
  change ∀ z, M.mem z D ↔ M.mem z B ∧ ∃ i, M.atPair g i z at d
  refine ⟨D,fun _ h => ((d _).mp h).1,?_,fun _ h => (d _).mpr ⟨(m.2 _ h).1,_,(m.2 _ h).2⟩⟩
  obtain ⟨R,p⟩ := M.relate D A (M.env g) (fun s => M.atPair (s 2) (s 1) (s 0)) (by sets16410)
  change M.Rel D A R (fun z i => M.atPair g i z) at p
  have e : M.AtMost D A := by
    apply disjoint_codes p
    · intro z hz
      obtain ⟨i,q⟩ := ((d _).mp hz).2
      exact ⟨i,(pair_domain m q).1,q⟩
    · exact fun _ _ _ _ _ _ q v => (map_at m q).symm.trans (map_at m v)
  obtain ⟨n,hn,y⟩ := a
  exact finite_of_le (ZFCModel.trans e (small_of_equinum y)) hn

theorem finite_rename (mj : M.Map j M.omega M.K) (nf : M.Map f M.K N)
    (mb : M.Map b M.omega N) (q : Subst M f j b) (fin : FinRange M j) :
    ∃ D, M.sub D N ∧ FiniteSet M D ∧ M.Map b M.omega D := by
  obtain ⟨A,a,u⟩ := fin
  obtain ⟨P,p⟩ := M.cut A (M.env M.K) (fun s => M.mem (s 0) (s 1)) (by sets16410)
  change ∀ i, M.mem i P ↔ M.mem i A ∧ M.mem i M.K at p
  obtain ⟨g,m,e⟩ := restrict_graph (S := P) (T := N) nf
    (fun _ h => ((p _).mp h).2) (fun _ h => (nf.2 _ ((p _).mp h).2).1)
  obtain ⟨D,s,t,d⟩ := image_finite m (finite_sub (fun _ h => ((p _).mp h).1) a)
  refine ⟨D,s,t,mb.1,fun i hi => ⟨?_,(mb.2 _ hi).2⟩⟩
  have h := (p _).mpr ⟨(u.2 _ hi).1,(mj.2 _ hi).1⟩
  rw [(subst_iff nf mj mb).mp q _ hi,← e _ h]
  exact d _ h

theorem Witness.forward (w : Witness M X V F N W U)
    (mr : M.Map r M.K X) (nf : Naming M F N r f)
    (mj : M.Map j M.omega M.K) (fin : FinRange M j)
    (mb : M.Map b M.omega N) (q : Subst M f j b) (hc : M.mem C F) (a : Holds M r j C) :
    Large M U (fun Y => Holds M Y b C) := by
  obtain ⟨D,d⟩ := M.cut W (push b (M.env C))
    (fun s => Holds M (s 0) (s 1) (s 2)) (by unfold Holds Subst; sets16410)
  obtain ⟨A,s,t,m⟩ := finite_rename mj nf.1 mb q fin
  refine ⟨D,w.realizes D A s t ⟨r,f,j,b,C,mr,nf.1,?_,mj,m,q,hc,a,d⟩,fun _ h => ((d _).mp h).2⟩
  intro i z p
  rw [← map_at nf.1 p]
  exact nf.2 _ (pair_domain nf.1 p).1

/-- Complete preservation and reflection on every internally finite
    parameter tuple, for every predicate of the semantic hull. -/
theorem Witness.truth (w : Witness M X V F N W U)
    (mr : M.Map r M.K X) (nf : Naming M F N r f)
    (mj : M.Map j M.omega M.K) (fin : FinRange M j)
    (mb : M.Map b M.omega N) (q : Subst M f j b) (hc : M.mem C F) :
    Holds M r j C ↔ Large M U (fun Y => Holds M Y b C) := by
  refine ⟨w.forward mr nf mj fin mb q hc,?_⟩
  intro l
  apply Classical.byContradiction
  intro n
  obtain ⟨D,d,c⟩ := w.calculus.neg hc
  obtain ⟨x,m,e⟩ := post mj mr
  have a := (subst_iff mr mj m).mpr e
  have h : Holds M r j D := ⟨x,(c _).mpr ⟨(w.calculus.space _).mpr m,
    fun v => n ⟨x,v,a⟩⟩,a⟩
  obtain ⟨Y,hy,v,y,hd,u⟩ := (l.both (w.forward mr nf mj fin mb q d h) w.ultra).hit w.ultra
  exact ((c _).mp hd).2 ((holds_iff w.calculus.semantics hc ((w.space _).mp hy)
    mb (w.calculus.semantics _ d _ hd) u).mp v)

end IU1796.History
