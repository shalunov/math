import IU13BNativeRule5AddressBook

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 8000000

open IU16410 IU16410.ZFCModel IU13B1.Large
namespace IU13B1.RankClock.Rule5.Scope
open _root_.IU13B1.RankClock.Rule5.Frame
variable {V : ZFCModel.{0}}


open HistoryMark
/-- Internal allocation from the model's injection of ω × ω into
ω. The first two columns are disjoint name and variable addresses.
The third column contributes the distinguished global address. -/
theorem allocate_address_book {P : V.obj} (prod : V.Product V.omega V.omega P) :
    ∃ EncName Var namedδ, AddressBook V EncName Var namedδ ∧
      V.sub EncName P ∧ V.sub Var P := by
  obtain ⟨g,gm,gi⟩ := V.omega_square prod
  let val (b i : V.obj) := V.app g (V.ordered b i)
  have zw := V.laws.infinity.1.1
  have ow : V.mem V.one V.omega := V.laws.infinity.1.2 _ zw
  have tw : V.mem V.two V.omega := V.laws.infinity.1.2 _ ow
  have vw {b i} (bw : V.mem b V.omega) (iw : V.mem i V.omega) : V.mem (val b i) V.omega :=
    (gm.2 _ ((prod _).mpr ⟨b,i,bw,iw,rfl⟩)).1
  have uniq {b i c j} (bw : V.mem b V.omega) (iw : V.mem i V.omega)
      (cw : V.mem c V.omega) (jw : V.mem j V.omega) (eq : val b i = val c j) : b = c ∧ i = j :=
    ordered_inj (M := V) (gi _ _ ((prod _).mpr ⟨b,i,bw,iw,rfl⟩) ((prod _).mpr ⟨c,j,cw,jw,rfl⟩) eq)
  obtain ⟨EncName,r⟩ := V.relate V.omega V.omega (push V.empty (V.env g))
    (fun t => ∃ p, p = V.ordered (t 2) (t 0) ∧ V.atPair (t 3) p (t 1)) (by sets16410)
  change V.Rel V.omega V.omega EncName (fun i z => ∃ p, p = V.ordered V.empty i ∧ V.atPair g p z) at r
  have em := (r.map (by
    intro i iw
    have p := (prod _).mpr ⟨V.empty,i,zw,iw,rfl⟩
    refine ⟨_,(gm.2 _ p).1,⟨_,rfl,(gm.2 _ p).2⟩,?_⟩
    rintro z _ ⟨_,rfl,hz⟩
    exact (map_at gm hz).symm)).1
  have er {i z} (iz : V.atPair EncName i z) : z = val V.empty i := by
    obtain ⟨iw,zw'⟩ := pair_domain em iz
    obtain ⟨_,rfl,pz⟩ := (r.2 _ _ iw zw').mp iz
    exact (map_at gm pz).symm
  obtain ⟨Var,v⟩ := V.relate V.omega V.omega (push V.one (V.env g))
    (fun t => ∃ p, p = V.ordered (t 2) (t 1) ∧ V.atPair (t 3) p (t 0)) (by sets16410)
  change V.Rel V.omega V.omega Var (fun t i => ∃ p, p = V.ordered V.one i ∧ V.atPair g p t) at v
  have vr {t i} (ti : V.atPair Var t i) : V.mem i V.omega ∧ t = val V.one i := by
    obtain ⟨_,_,tw',iw,eq⟩ := v.1 _ ti
    obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) eq
    obtain ⟨_,rfl,e⟩ := (v.2 _ _ tw' iw).mp ti
    exact ⟨iw,(map_at gm e).symm⟩
  have col {x y} (xw : V.mem x V.omega) (yw : V.mem y V.omega)
      (lt : V.mem x y) {i j} (iw : V.mem i V.omega) (jw : V.mem j V.omega) :
      val x i ≠ val y j := fun eq => not_self V y ((uniq xw iw yw jw eq).1 ▸ lt)
  have zo : V.mem V.empty V.one := at_top _ _
  have ot : V.mem V.one V.two := at_top _ _
  have zt : V.mem V.empty V.two := below_top zo
  refine ⟨EncName,Var,val V.two V.empty,
    ⟨em,?_,?_,?_,vw tw zw,?_,?_⟩,fun _ p => (prod _).mpr (r.1 _ p),
    fun _ p => (prod _).mpr (v.1 _ p)⟩
  · intro i j iw jw eq
    rw [er (em.2 _ iw).2,er (em.2 _ jw).2] at eq
    exact (uniq zw iw zw jw eq).2
  · intro i z iz j zj
    exact col zw ow zo (pair_domain em iz).1 (vr zj).1 ((er iz).symm.trans (vr zj).2)
  · intro i z iz
    rw [er iz]
    exact col zw tw zt (pair_domain em iz).1 zw
  · intro j gj
    exact col ow tw ot (vr gj).1 zw (vr gj).2.symm
  · intro i iw
    refine ⟨val V.one i,vw ow iw,?_,col ow tw ot iw zw⟩
    intro j
    constructor
    · intro ij
      exact (uniq ow iw ow (vr ij).1 (vr ij).2).2.symm
    · intro eq
      subst j
      exact (v.2 _ _ (vw ow iw) iw).mpr
        ⟨_,rfl,(gm.2 _ ((prod _).mpr ⟨V.one,i,ow,iw,rfl⟩)).2⟩


/-- Allocate the fixed tables, singleton global and the free-slot-zero
addresses for the history mark before selecting any inaccessible τ.
Their rank bounds hold simultaneously at every possible selection. -/
theorem finite_address_setup {δ H P Raw : V.obj}
    (d : Inaccessible V δ) (h : levels V δ H) (sy : Frame.Syntax V P Raw) (Pool : V.obj) :
    ∃ EncName Var namedδ Global Names z j,
      AddressBook V EncName Var namedδ ∧
      (∀ i x, V.atPair Global i x ↔ i = namedδ ∧ x = δ) ∧
      FiniteNames V EncName Pool Names ∧
      V.atPair EncName V.empty z ∧ V.mem z V.omega ∧ V.mem j V.omega ∧
      (∀ i, ¬ V.atPair Var z i) ∧ (∀ i, V.atPair Var j i ↔ i = V.empty) ∧
      (∀ x, ¬ V.atPair Global z x) ∧ (∀ x, ¬ V.atPair Global j x) ∧
      ∀ τ, V.mem τ δ → Inaccessible V τ → V.mem Var (V.app H τ) ∧ V.mem EncName (V.app H τ) := by
  obtain ⟨EncName,Var,namedδ,book,es,vs⟩ := allocate_address_book sy.1
  obtain ⟨Names,stock⟩ := finite_names_stock V Pool book.enc
  let Global := HistoryMark.names V namedδ δ
  have gl (i x) : V.atPair Global i x ↔ i = namedδ ∧ x = δ := HistoryMark.name_read
  have zw := V.laws.infinity.1.1
  have addr := (book.enc.2 _ zw).2
  obtain ⟨j,jw,ji,jg⟩ := book.variables _ zw
  refine ⟨EncName,Var,namedδ,Global,Names,_,j,book,gl,stock,addr,
    (book.enc.2 _ zw).1,jw,book.privateVar _ _ addr,ji,
    fun _ p => book.privateGlobal _ _ addr ((gl _ _).mp p).1,fun _ p => jg ((gl _ _).mp p).1,?_⟩
  intro τ td ha
  obtain ⟨W,w⟩ := h.restrict d.1.1 td
  have ωr := rank_omega_mem ha w
  have pr := limit_rank_product_object ha w ωr ωr sy.1
  rw [h.agree w d.1.1 (below_top td) (at_top _ _)]
  exact ⟨rank_subset_mem w pr vs,rank_subset_mem w pr es⟩

end IU13B1.RankClock.Rule5.Scope
