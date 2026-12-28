import NativeBook1634

/-! Read the actual ground decision table in the same generic.
A single ground family then bounds the entire power set in the quotient. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2500000
namespace IU1634.Native
open IU16410 (ZFCModel ordered_inj)
open IU16410.CohenRealization IU16410.ZFCModel IU11121.Forcing

noncomputable section
variable {V : ZFCModel.{0}} {P Q R : Poset V} {G : Set V.obj} {A Y o a u p : V.obj}

abbrev model (e : Coded V R) (g : Generic R G) (o : V.obj) (z : (carrier e g o).ZFC) :
    ZFCModel.{0} := ⟨carrier e g o,z⟩

theorem book_read (c : Coded V P) (d : Coded V Q) (e : Coded V R)
    (w : Boxed P Q R) (cl : Closed P) (cc : Chain Q V.omega) (hu : Top P u)
    (sz : V.AtMost A V.omega) (y : ∀ x q, V.mem x A → Q.valid q →
      V.atPair Y x (w.pack u q)) (g : Generic R G) (h : o ∈ G) (a : V.obj) :
    ∃ T, V.sub T Y ∧ V.AtMost T V.omega ∧ ∀ x, V.mem x A →
      ((carrier e g o).atPair (g.name a) (inc g o x) (inc g o V.empty) ↔
        ∃ q ∈ G, V.atPair T x q) := by
  obtain ⟨v,hv,T,sub,k,r⟩ := g.meet_below h (ground_decides e g (bookDP e o a A Y))
    (fun _ l => book_below c d e w cl cc hu sz y l.1 o a)
  refine ⟨T,sub,k,?_⟩
  intro x hx
  rw [seen_mark e g h]
  constructor
  · rintro ⟨p,hp,m⟩
    obtain ⟨b,hb,i,j⟩ := g.directed v hv p hp
    obtain ⟨s,hs,q,f,z⟩ := g.meet_below hb
      (ground_decides e g (R:=Hit R T x)
        (hitDP e (DF.const _ T) (DF.const _ x) (DF.input _)))
      (fun _ l => (r _ _ hx (l.trans i)).2 (InName.mono m (l.trans j)))
    exact ⟨q,g.weaker s hs q z,f⟩
  · rintro ⟨q,hq,b⟩
    obtain ⟨t,ht,i,j⟩ := g.directed v hv q hq
    exact ⟨t,ht,(r _ _ hx i).1 ⟨_,b,j⟩⟩

def TableBank (V : ZFCModel.{0}) (R : Poset V) (G : Set V.obj)
    (g : Generic R G) (o A B : V.obj) :=
  ∀ t, (∀ i, g.mem i t → g.mem i (inc g o A)) →
    ∃ T, V.mem T B ∧ ∀ x, V.mem x A →
      (g.mem (inc g o x) t ↔ ∃ q ∈ G, V.atPair T x q)

theorem books_bank (c : Coded V P) (d : Coded V Q) (e : Coded V R)
    (w : Boxed P Q R) (cl : Closed P) (cc : Chain Q V.omega) (hu : Top P u)
    (sz : V.AtMost A V.omega) (y : ∀ x q, V.mem x A → Q.valid q →
      V.atPair Y x (w.pack u q)) (g : Generic R G) (h : o ∈ G)
    (z : (carrier e g o).ZFC) {B : V.obj}
    (b : ∀ T, V.sub T Y → V.AtMost T V.omega → V.mem T B) :
    TableBank V R G g o A B := by
  let E := model e g o z
  intro t sub
  obtain ⟨D,j⟩ := E.cartesian t (E.singleton (inc g o V.empty))
  obtain ⟨a,rfl⟩ := (readback g).2.1 D
  obtain ⟨T,k,l,r⟩ := book_read c d e w cl cc hu sz y g h a
  refine ⟨T,b _ k l,?_⟩
  intro x hx
  rw [←r _ hx]
  change E.mem (inc g o x) t ↔ E.atPair _ _ _
  constructor
  · exact fun m => (j _).mpr ⟨_,_,m,(E.singleton_iff_mem _ _).mpr rfl,rfl⟩
  · intro m
    obtain ⟨_,_,q,_,eq⟩ := (j _).mp m
    obtain ⟨rfl,_⟩ := ordered_inj (M:=E) eq
    exact q

theorem bank_bound (e : Coded V R) (g : Generic R G) (h : o ∈ G)
    (z : (carrier e g o).ZFC) {B K : V.obj} (l : V.AtMost B K)
    (u : TableBank V R G g o A B) :
    (carrier e g o).AtMost ((carrier e g o).power (inc g o A)) (inc g o K) := by
  let E := model e g o z
  obtain ⟨F,r,_,_⟩ := (world e g h).interpretation
  obtain ⟨W,w⟩ := E.defineRel (E.power (inc g o A)) (inc g o B)
    (fun x T => ∀ i, E.mem i (inc g o A) → (E.mem i x ↔
      ∃ q, E.mem q (g.name F) ∧ E.atPair T i q)) (by slots1634)
  obtain ⟨f,fm,j⟩ := l
  obtain ⟨m,t⟩ := inc_map e g h fm
  have le : E.AtMost (inc g o B) (inc g o K) := by
    refine ⟨_,m,?_⟩
    intro x y hx hy eq
    obtain ⟨i,hi,rfl⟩ := (inc_members g h _ _).mp hx
    obtain ⟨j',hj,rfl⟩ := (inc_members g h _ _).mp hy
    rw [t i hi,t j' hj] at eq
    exact congrArg _ (j _ _ hi hj (inc_injective e g h eq))
  apply IU16410.ZFCModel.trans _ le
  apply disjoint_codes w
  · intro x hx
    obtain ⟨T,k,p⟩ := u x ((E.laws.power_spec _ _).mp hx)
    refine ⟨inc g o T,(inc_mem e g h _ _).mpr k,?_⟩
    intro i hi
    obtain ⟨n,hn,rfl⟩ := (inc_members g h _ _).mp hi
    refine (p _ hn).trans ?_
    constructor
    · rintro ⟨q,hq,a⟩
      exact ⟨_,(r g _).mpr ⟨q,hq,rfl⟩,(inc_entry e g h _ _ _).mpr a⟩
    · rintro ⟨v,hv,a⟩
      obtain ⟨q,hq,rfl⟩ := (r g _).mp hv
      exact ⟨q,hq,(inc_entry e g h _ _ _).mp a⟩
  · intro x y T hx hy _ i j
    apply E.laws.ext
    intro a
    exact ⟨fun m => ((i _ ((E.laws.power_spec _ _).mp hx _ m)).trans
      (j _ ((E.laws.power_spec _ _).mp hx _ m)).symm).mp m,
      fun m => ((j _ ((E.laws.power_spec _ _).mp hy _ m)).trans
        (i _ ((E.laws.power_spec _ _).mp hy _ m)).symm).mp m⟩
end
end IU1634.Native
