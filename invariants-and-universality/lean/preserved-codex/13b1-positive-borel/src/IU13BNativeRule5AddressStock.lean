import IU13BNativeRule5RegisterStretch
import IU13BNativeRule5ParseNames

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 8000000

open IU16410 IU16410.ZFCModel IU13B1.Large
namespace IU13B1.RankClock.Rule5.Scope
open _root_.IU13B1.RankClock.Rule5.Frame
variable {V : ZFCModel.{0}}


/-- Local name addresses are distinct and never coincide with a
variable operand or the single global address. -/
structure AddressBook (V : ZFCModel.{0}) (EncName Var namedδ : V.obj) : Prop where
  enc : V.Map EncName V.omega V.omega
  inj : V.InjOn EncName V.omega
  privateVar : ∀ i z, V.atPair EncName i z → ∀ j, ¬ V.atPair Var z j
  privateGlobal : ∀ i z, V.atPair EncName i z → z ≠ namedδ
  globalNat : V.mem namedδ V.omega
  globalVar : ∀ j, ¬ V.atPair Var namedδ j
  «variables» : ∀ i, V.mem i V.omega → ∃ t, V.mem t V.omega ∧
    (∀ j, V.atPair Var t j ↔ j = i) ∧ t ≠ namedδ

/-- Append a single constant to the end of an internal finite list. -/
private theorem append_value {F n Pool x : V.obj} (m : V.Map F n Pool) (xp : V.mem x Pool) :
    ∃ G, V.Map G (V.succ n) Pool ∧ V.atPair G n x ∧
      (∀ i y, V.atPair F i y → V.atPair G i y) ∧
      ∀ i y, V.atPair G i y → V.atPair F i y ∨ (i = n ∧ y = x) := by
  obtain ⟨G,g⟩ := V.relate (V.succ n) Pool (push n (push x (V.env F)))
    (fun s => V.atPair (s 4) (s 0) (s 1) ∨ (s 0 = s 2 ∧ s 1 = s 3)) (by sets16410)
  change V.Rel (V.succ n) Pool G (fun i y => V.atPair F i y ∨ (i = n ∧ y = x)) at g
  have gm := (g.map (by
    intro i ii
    rcases (V.mem_succ _ _).mp ii with h|rfl
    · refine ⟨_,(m.2 _ h).1,.inl (m.2 _ h).2,?_⟩
      rintro y _ (p|⟨rfl,_⟩)
      · exact (map_at m p).symm
      · exact (not_self V _ h).elim
    · refine ⟨_,xp,.inr ⟨rfl,rfl⟩,?_⟩
      rintro y _ (p|⟨_,eq⟩)
      · exact (not_self V _ (pair_domain m p).1).elim
      · exact eq)).1
  refine ⟨G,gm,(g.2 _ _ (at_top _ _) xp).mpr (.inr ⟨rfl,rfl⟩),?_,?_⟩
  · intro i y p
    obtain ⟨hi,hy⟩ := pair_domain m p
    exact (g.2 _ _ (below_top hi) hy).mpr (.inl p)
  · intro i y p
    obtain ⟨hi,hy⟩ := pair_domain gm p
    exact (g.2 _ _ hi hy).mp p

/-- q may be nonstandard. Its entire initial segment is copied by
one internal identity graph. The external list is used only for the
fixed, standard number of additional constants. -/
private theorem finite_values {q Pool : V.obj} (qw : V.mem q V.omega)
    (good : V.obj → Prop) (pool : ∀ x, good x → V.mem x Pool)
    (indices : ∀ i, V.mem i q → good i)
    (xs : List V.obj) (constants : ∀ x, x ∈ xs → good x) :
    ∃ n F, V.mem n V.omega ∧ V.Map F n Pool ∧
      (∀ i, V.mem i q → V.atPair F i i) ∧
      (∀ x, x ∈ xs → ∃ i, V.atPair F i x) ∧
      ∀ i y, V.atPair F i y → good y := by
  induction xs with
  | nil =>
    obtain ⟨F,f⟩ := V.relate q Pool (V.env q) (fun s => s 0 = s 1) (by int16410)
    change V.Rel q Pool F (fun i x => i = x) at f
    have m := (f.map (fun i iq =>
      ⟨i,pool _ (indices _ iq),rfl,fun _ _ e => e.symm⟩)).1
    refine ⟨q,F,qw,m,fun i iq => (f.2 _ _ iq (pool _ (indices _ iq))).mpr rfl,
      fun _ e => (List.not_mem_nil e).elim,?_⟩
    intro i y fy
    obtain ⟨iq,yp⟩ := pair_domain m fy
    exact (f.2 _ _ iq yp).mp fy ▸ indices _ iq
  | cons x xs ih =>
    have hx := constants x (by simp)
    obtain ⟨n,F,nw,m,ix,tail,g⟩ := ih (fun z h => constants z (List.mem_cons_of_mem _ h))
    obtain ⟨G,gm,gn,kept,read⟩ := append_value m (pool _ hx)
    refine ⟨_,G,V.laws.infinity.1.2 _ nw,gm,fun i iq => kept _ _ (ix i iq),?_,?_⟩
    · intro y h
      rcases List.mem_cons.mp h with rfl|ys
      · exact ⟨_,gn⟩
      · obtain ⟨i,fi⟩ := tail _ ys
        exact ⟨i,kept _ _ fi⟩
    · intro i y p
      exact (read _ _ p).elim (g i y) (fun e => e.2.symm ▸ hx)

/-- Move the finite value list to the real local-name addresses.
Every edge comes from a list entry, so there are neither extra name
values nor accidental variables in the resulting dictionary. -/
theorem address_book_values {U Var Global EncName namedδ δ Pool Names q : V.obj}
    (du : V.mem δ U) (stock : FiniteNames V EncName Pool Names)
    (book : AddressBook V EncName Var namedδ)
    (gl : ∀ j x, V.atPair Global j x ↔ j = namedδ ∧ x = δ)
    (qw : V.mem q V.omega)
    (good : V.obj → Prop) (pool : ∀ x, good x → V.mem x Pool)
    (scope : ∀ x, good x → V.mem x U)
    (indices : ∀ i, V.mem i q → good i)
    (xs : List V.obj) (constants : ∀ x, x ∈ xs → good x) :
    ∃ Nm, V.mem Nm Names ∧ (∀ j x, V.atPair Nm j x → good x) ∧
      Variables V Var Nm Global ∧ Named V U Var Nm Global δ ∧
      (∀ i, V.mem i q → Named V U Var Nm Global i) ∧
      ∀ x, x ∈ xs → Named V U Var Nm Global x := by
  obtain ⟨n,F,nw,fm,ix,fx,valid⟩ := finite_values qw good pool indices xs constants
  obtain ⟨D,d⟩ := V.cut V.omega (push n (V.env EncName))
    (fun s => ∃ i, V.mem i (s 1) ∧ V.atPair (s 2) i (s 0)) (by sets16410)
  change ∀ t, V.mem t D ↔ V.mem t V.omega ∧ ∃ i, V.mem i n ∧ V.atPair EncName i t at d
  obtain ⟨Nm,r⟩ := V.relate D Pool (push n (push EncName (V.env F)))
    (fun s => ∃ i, V.mem i (s 2) ∧ V.atPair (s 3) i (s 0) ∧ V.atPair (s 4) i (s 1))
    (by sets16410)
  change V.Rel D Pool Nm (fun t x => ∃ i, V.mem i n ∧ V.atPair EncName i t ∧ V.atPair F i x) at r
  have nm := (r.map (by
    intro t td
    obtain ⟨i,ii,ie⟩ := ((d _).mp td).2
    obtain ⟨xp,fi⟩ := fm.2 _ ii
    refine ⟨_,xp,⟨i,ii,ie,fi⟩,?_⟩
    rintro y _ ⟨j,ji,je,fj⟩
    have eq := book.inj _ _ (V.omega_ord.1 _ nw _ ii) (V.omega_ord.1 _ nw _ ji)
      ((map_at book.enc ie).trans (map_at book.enc je).symm)
    subst j
    exact (map_at fm fj).symm)).1
  have member := (stock _).mpr ⟨n,D,nw,nm,fun _ td => ((d _).mp td).2⟩
  have read {t x} (p : V.atPair Nm t x) :
      ∃ i, V.mem i n ∧ V.atPair EncName i t ∧ V.atPair F i x :=
    (r.2 _ _ (pair_domain nm p).1 (pair_domain nm p).2).mp p
  have named {i x} (fi : V.atPair F i x) : Named V U Var Nm Global x := by
    obtain ⟨ii,xp⟩ := pair_domain fm fi
    obtain ⟨tw,ie⟩ := book.enc.2 _ (V.omega_ord.1 _ nw _ ii)
    have td := (d _).mpr ⟨tw,i,ii,ie⟩
    have nx := (r.2 _ _ td xp).mpr ⟨i,ii,ie,fi⟩
    refine ⟨scope _ (valid _ _ fi),_,tw,book.privateVar _ _ ie,?_⟩
    intro y
    constructor
    · rintro (ny|gy)
      · exact (map_at nm ny).symm.trans (map_at nm nx)
      · exact (book.privateGlobal _ _ ie ((gl _ _).mp gy).1).elim
    · rintro rfl
      exact .inl nx
  refine ⟨Nm,member,?_,?_,⟨du,namedδ,book.globalNat,book.globalVar,?_⟩,
    fun i iq => named (ix _ iq),?_⟩
  · intro j x p
    obtain ⟨_,_,_,fi⟩ := read p
    exact valid _ _ fi
  · intro i iw
    obtain ⟨t,tw,atVar,ng⟩ := book.variables _ iw
    refine ⟨t,tw,atVar,?_,fun _ p => ng ((gl _ _).mp p).1⟩
    intro x p
    obtain ⟨_,_,ie,_⟩ := read p
    exact book.privateVar _ _ ie _ ((atVar _).mpr rfl)
  · intro x
    constructor
    · rintro (p|p)
      · obtain ⟨_,_,ie,_⟩ := read p
        exact (book.privateGlobal _ _ ie rfl).elim
      · exact ((gl _ _).mp p).2
    · intro eq
      exact .inr ((gl _ _).mpr ⟨rfl,eq⟩)
  · intro x hx
    obtain ⟨_,fi⟩ := fx x hx
    exact named fi

end IU13B1.RankClock.Rule5.Scope
