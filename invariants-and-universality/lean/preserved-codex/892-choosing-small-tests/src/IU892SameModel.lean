import IU892IndicatorBridge

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1200000

noncomputable section
namespace IU892Transfer
open IU.SmallTests
universe u
variable {X : Type u} [L.Structure X] {w : X}

abbrev baseSets (Z : ZF X) (w : X) : IU16410.Sets.{u} where
  obj := X
  mem := In
  empty := Z.empty.choose
  pair a b := (Z.pair a b).choose
  sUnion a := (Z.union a).choose
  power a := (Z.power a).choose
  omega := w
  app := fun _ _ => Z.empty.choose
  omegaOne := w
  omegaTwo := w
  K := w

theorem canonicalSucc (Z : ZF X) (w i : X) : Succ ((baseSets Z w).succ i) i := by
  intro x
  let s := (Z.pair i i).choose
  let p := (Z.pair i s).choose
  refine ((Z.union p).choose_spec x).trans ?_
  constructor
  · rintro ⟨y,hy,h⟩
    rcases ((Z.pair i s).choose_spec y).mp hy with rfl|rfl
    · exact .inl h
    · exact .inr ((((Z.pair i i).choose_spec _).mp h).elim id id)
  · rintro (h|h)
    · exact ⟨i,((Z.pair i s).choose_spec i).mpr (.inl rfl),h⟩
    · exact ⟨s,((Z.pair i s).choose_spec s).mpr (.inr rfl),
        ((Z.pair i i).choose_spec x).mpr (.inl h)⟩

theorem inductive_iff (Z : ZF X) (w a : X) :
    (baseSets Z w).inductiveSet a ↔ InductiveSet a := by
  constructor
  · rintro ⟨h,t⟩
    refine ⟨⟨_,Z.empty.choose_spec,h⟩,fun i j hi hj => ?_⟩
    have e : j = (baseSets Z w).succ i :=
      Z.ext fun x => (hj x).trans (canonicalSucc Z w i x).symm
    exact e.symm ▸ t i hi
  · rintro ⟨⟨z,hz,h⟩,t⟩
    exact ⟨by change Z.empty.choose ∈ₘ a; rwa [← Z.uniqEmpty hz Z.empty.choose_spec],fun i hi => t i _ hi (canonicalSucc Z w i)⟩

/-- Same carrier, membership and omega. Unconstrained fields of Sets
are unused by Model, AD and the readout. -/
abbrev native (Z : ZF X) (hw : Omega w) : IU823FO.Model.{u} where
  toSets := baseSets Z w
  ext _ _ h := Z.ext h
  empty_spec := Z.empty.choose_spec
  pair_spec a b := (Z.pair a b).choose_spec
  union_spec a := (Z.union a).choose_spec
  power_spec a := (Z.power a).choose_spec
  infinity := ⟨(inductive_iff Z w w).mpr hw.1,
    fun a ha => hw.2 a ((inductive_iff Z w a).mp ha)⟩
  foundation a h := Z.foundation a (by
    by_contra hn
    exact h (Z.uniqEmpty (fun x hx => hn ⟨x,hx⟩) Z.empty.choose_spec))
  separation := IU892IndicatorBridge.sep_schema Z
  replacement := IU892IndicatorBridge.repl_schema Z

variable (Z : ZF X) (hw : Omega w)
local notation "B" => native Z hw

theorem ordered (x y : X) : OP ((native Z hw).ordered x y) x y :=
  ⟨(native Z hw).singleton x,(native Z hw).pair x y,fun i => ((native Z hw).pair_spec x x i).trans (Iff.of_eq (or_self _)),
    (native Z hw).pair_spec x y,(native Z hw).pair_spec _ _⟩

theorem atPair (f x y : X) : (native Z hw).atPair f x y ↔ Get f x y := by
  refine ⟨fun h => ⟨_,ordered Z hw x y,h⟩,?_⟩
  rintro ⟨p,h,hp⟩
  rw [Z.uniqOp h (ordered Z hw x y)] at hp; exact hp

theorem read_get {a b f x y : X} (h : MapTo f a b) (e : Get f x y) :
    IU823FO.read B f x = y :=
  IU823FO.pick_spec (p:=(native Z hw).atPair f x) ((atPair Z hw _ _ _).mpr e)
    (fun _ k => h.single ((atPair Z hw _ _ _).mp k) e)

theorem map_graph {f : X} (h : MapTo f w w) :
    IU823FO.Graph (IU823FO.val B f) f := by
  have ev (i : IU823FO.N B) : Get f i.v (IU823FO.val B f i).v := by
    obtain ⟨y,hy⟩ := h.total i.ok
    let j : IU823FO.N B := ⟨y,h.range hy⟩
    have e : IU823FO.val B f i = j := by
      unfold IU823FO.val; rw [read_get Z hw h hy]
      exact IU823FO.asN_v j
    rw [e]
    exact hy
  intro t
  constructor
  · intro ht
    obtain ⟨i,y,hi,hp⟩ := h.1.1 _ ht
    let n : IU823FO.N B := ⟨i,hi⟩
    exact ⟨n,Z.uniqOp hp (by rw [← h.single (show Get f i y from ⟨_,hp,ht⟩) (ev n)]
                             exact ordered Z hw i y)⟩
  · rintro ⟨i,rfl⟩
    exact (atPair Z hw _ _ _).mpr (ev i)

theorem graph_at {p : IU823FO.Fn B} {f : X} (g : IU823FO.Graph p f)
    (i : IU823FO.N B) : Get f i.v (p i).v :=
  (atPair Z hw _ _ _).mp ((g _).mpr ⟨i,rfl⟩)

theorem graph_map {p : IU823FO.Fn B} {f : X} (g : IU823FO.Graph p f) :
    MapTo f w w := by
  have ev {x y : X} (e : Get f x y) : ∃ i : IU823FO.N B, x = i.v ∧ y = (p i).v := by
    obtain ⟨i,h⟩ := (g _).mp ((atPair Z hw _ _ _).mpr e)
    exact ⟨i,IU823FO.op_inj (M:=B) h⟩
  refine ⟨⟨?_,?_,?_⟩,?_⟩
  · intro t ht
    obtain ⟨i,rfl⟩ := (g _).mp ht
    exact ⟨_,_,i.ok,ordered Z hw _ _⟩
  · exact fun i hi => ⟨_,graph_at Z hw g ⟨i,hi⟩⟩
  · intro x y z e d
    obtain ⟨i,hi,hy⟩ := ev e
    obtain ⟨j,hj,hz⟩ := ev d
    obtain rfl := IU823FO.N.ext (hi.symm.trans hj)
    exact hy.trans hz.symm
  · intro x y e
    obtain ⟨i,_,rfl⟩ := ev e
    exact (p i).ok

end IU892Transfer
