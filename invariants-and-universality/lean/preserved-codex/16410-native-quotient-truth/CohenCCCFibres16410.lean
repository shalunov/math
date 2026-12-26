import CohenGroundCCC16410
import CohenQuotientZFConstants16410

/-! Ground countable possible-value fibers for real functions in the
same Cohen quotient, before any cardinal specifications of that
quotient are assumed. The actual generic meets a coded no-clash test. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2700000

namespace IU16410.CohenRealization
open IU11121.Forcing ZFCModel BinaryNames
variable {V : ZFCModel.{0}} {F : GenericFilter V}

private theorem concrete_check_pair (cover : TransitiveCover V) (g : GenericOnAdd F) (x y : V.obj) :
    groundQuotientMap cover g (V.pair x y) =
    (cohenQuotientSets cover g).pair (groundQuotientMap cover g x) (groundQuotientMap cover g y) := by
  apply (concrete_cohen_val_operations cover g).ext
  intro z
  refine (groundQuotientMap_members cover g (V.pair x y) z).trans ?_
  refine Iff.trans ?_ (cohen_quotient_pair_spec g (groundQuotientMap cover g x)
    (groundQuotientMap cover g y) z).symm
  constructor
  · rintro ⟨u,p,e⟩
    exact ((V.laws.pair_spec _ _ _).mp p).elim (fun q => .inl (q ▸ e.symm)) (fun q => .inr (q ▸ e.symm))
  · rintro (e|e)
    · exact ⟨x,(V.laws.pair_spec _ _ _).mpr (.inl rfl),e.symm⟩
    · exact ⟨y,(V.laws.pair_spec _ _ _).mpr (.inr rfl),e.symm⟩

theorem concrete_check_ordered (cover : TransitiveCover V) (g : GenericOnAdd F) (x y : V.obj) :
    groundQuotientMap cover g (V.ordered x y) =
    (cohenQuotientSets cover g).ordered (groundQuotientMap cover g x) (groundQuotientMap cover g y) := by
  unfold Sets.ordered Sets.singleton
  rw [concrete_check_pair,concrete_check_pair,concrete_check_pair]

theorem concrete_check_atPair (cover : TransitiveCover V) (g : GenericOnAdd F) (a x y : V.obj) :
    (cohenQuotientSets cover g).atPair (groundQuotientMap cover g a)
      (groundQuotientMap cover g x) (groundQuotientMap cover g y) ↔ V.atPair a x y := by
  unfold Sets.atPair
  rw [← concrete_check_ordered cover g x y]
  exact groundQuotientMap_mem_iff cover g _ _

/-- The ordinary relation-name interface, on THIS concrete carrier.
Each condition is internally valid and read by the original F. -/
theorem concrete_relation_names (cover : TransitiveCover V) (g : GenericOnAdd F)
    (A : V.obj) (y : g.Domain) :
    ∃ a : V.obj, ∀ x, V.mem x A →
      (g.mem (groundQuotientMap cover g x) y ↔
        ∃ p, V.AddCondition p ∧ F.holds p ∧ V.atPair a x p) := by
  refine Quotient.inductionOn y ?_
  intro raw
  obtain ⟨D,hD,aD⟩ := cover A
  obtain ⟨C,eq⟩ := check_chart_exists V D hD
  have AC : V.mem A C.domain := eq.symm ▸ aD
  obtain ⟨P,hP⟩ := V.poset
  let pars := push P (push A (push C.graph (V.env raw)))
  let T := fun (s : Nat → V.obj) => V.mem (s 0) (s 3) ∧ V.mem (s 1) (s 2) ∧
    ∃ u, V.atPair (s 4) (s 0) u ∧ CodeMember V (s 2) (s 1) u (s 5)
  have d : V.D (fun s => V.mem (s 0) (s 6) ∧ V.mem (s 1) (s 5) ∧
    ∃ u, V.atPair (s 7) (s 0) u ∧ CodeMember V (s 5) (s 1) u (s 8)) := by
    apply ZFCModel.D.both (ZFCModel.D.atom V 0 6)
    apply ZFCModel.D.both (ZFCModel.D.atom V 1 5)
    apply ZFCModel.D.some
    exact (ZFCModel.D.atPair V 8 1 0).both (dCodeMember V 6 2 0 9)
  obtain ⟨a,code⟩ := bounded_name V A P pars T d (fun _ _ h => ⟨h.1,h.2.1⟩)
  have read (x p : V.obj) : V.atPair a x p ↔ V.mem x A ∧ V.mem p P ∧
      ∃ u, V.atPair C.graph x u ∧ CodeMember V P p u raw := code x p
  refine ⟨a,fun x xA => ?_⟩
  have xC := C.transitive A AC x xA
  rw [groundQuotientMap_agrees cover g C xC]
  change Member (addOrder V) {p | F.holds p} (V.app C.graph x) raw ↔ _
  constructor
  · rintro ⟨p,pF,pr⟩
    have pv := F.condition _ pF
    exact ⟨p,pv,pF,(read _ _).mpr ⟨xA,(hP _).mpr pv,_,(C.coded.2 _ xC).2,
      (codeMember_iff cover hP pv).mpr pr⟩⟩
  · rintro ⟨p,pv,pF,pr⟩
    obtain ⟨_,_,u,entry,member⟩ := (read _ _).mp pr
    have e := map_at C.coded entry
    exact ⟨p,pF,e.symm ▸ (codeMember_iff cover hP pv).mp member⟩

private def EdgeAt (V : ZFCModel.{0}) (P f p a x y : V.obj) : Prop :=
  ∃ z u, z = V.ordered x y ∧ V.atPair f z u ∧ CodeMember V P p u a

private theorem dEdgeAt (V : ZFCModel.{0}) (P f p a x y : Nat) :
    V.D (fun s => EdgeAt V (s P) (s f) (s p) (s a) (s x) (s y)) := by
  unfold EdgeAt
  apply ZFCModel.D.some
  apply ZFCModel.D.some
  exact (ZFCModel.D.orderedEq V 1 (x+2) (y+2)).both
    ((ZFCModel.D.atPair V (f+2) 1 0).both (dCodeMember V (P+2) (p+2) 0 (a+2)))

private theorem edge_mono (cover : TransitiveCover V) {P f p q a x y : V.obj}
    (hP : ∀ t, V.mem t P ↔ V.AddCondition t) (ref : Below V P q p)
    (h : EdgeAt V P f p a x y) : EdgeAt V P f q a x y := by
  obtain ⟨z,u,eq,fu,pr⟩ := h
  have l := (below_iff hP _ _).mp ref
  exact ⟨z,u,eq,fu,(codeMember_iff cover hP l.1).mpr
    (((codeMember_iff cover hP l.2.1).mp pr).mono l)⟩

private theorem seen_edge (cover : TransitiveCover V) (g : GenericOnAdd F)
    {P a x y : V.obj} {C : CheckChart V} (hP : ∀ p, V.mem p P ↔ V.AddCondition p)
    (xyC : V.mem (V.ordered x y) C.domain) :
    (cohenQuotientSets cover g).atPair (g.name a)
      (groundQuotientMap cover g x) (groundQuotientMap cover g y) ↔
      ∃ p, F.holds p ∧ EdgeAt V P C.graph p a x y := by
  unfold Sets.atPair
  rw [← concrete_check_ordered cover g x y,groundQuotientMap_agrees cover g C xyC]
  change Member (addOrder V) {p | F.holds p} (V.app C.graph (V.ordered x y)) a ↔ _
  constructor
  · rintro ⟨p,pF,member⟩
    exact ⟨p,pF,_,_,rfl,(C.coded.2 _ xyC).2,
      (codeMember_iff cover hP (F.condition _ pF)).mpr member⟩
  · rintro ⟨p,pF,z,u,rfl,entry,member⟩
    have e := map_at C.coded entry
    exact ⟨p,pF,e.symm ▸ (codeMember_iff cover hP (F.condition _ pF)).mp member⟩

private def Clash (V : ZFCModel.{0}) (P f A B p a : V.obj) : Prop :=
  ∃ x y z, V.mem x A ∧ V.mem y B ∧ V.mem z B ∧ y ≠ z ∧
    EdgeAt V P f p a x y ∧ EdgeAt V P f p a x z

private theorem dClash (V : ZFCModel.{0}) (P f A B p a : Nat) :
    V.D (fun s => Clash V (s P) (s f) (s A) (s B) (s p) (s a)) := by
  unfold Clash
  apply ZFCModel.D.some
  apply ZFCModel.D.some
  apply ZFCModel.D.some
  exact (ZFCModel.D.atom V 2 (A+3)).both ((ZFCModel.D.atom V 1 (B+3)).both
    ((ZFCModel.D.atom V 0 (B+3)).both ((ZFCModel.D.equal V 1 0).neg.both
      ((dEdgeAt V (P+3) (f+3) (p+3) (a+3) 2 1).both (dEdgeAt V (P+3) (f+3) (p+3) (a+3) 2 0)))))

private theorem dClashFree (V : ZFCModel.{0}) (P f A B p a : Nat) :
    V.D (fun s => ∀ q, Below V (s P) q (s p) → ¬ Clash V (s P) (s f) (s A) (s B) q (s a)) := by
  apply ZFCModel.D.every
  exact (dBelow V (P+1) 0 (p+1)).imp (dClash V (P+1) (f+1) (A+1) (B+1) 0 (a+1)).neg

private theorem clash_split_dense {P f A B a : V.obj} (hP : ∀ p, V.mem p P ↔ V.AddCondition p) :
    ∃ K, V.Dense K ∧ ∀ p, V.mem p K →
      Clash V P f A B p a ∨ ∀ q, Below V P q p → ¬ Clash V P f A B q a := by
  obtain ⟨K,code⟩ := V.cut P (push P (push f (push A (push B (V.env a))))) _
    ((dClash V 1 2 3 4 0 5).either (dClashFree V 1 2 3 4 0 5))
  have read (p) : V.mem p K ↔ V.mem p P ∧
      (Clash V P f A B p a ∨ ∀ q, Below V P q p → ¬ Clash V P f A B q a) := code p
  refine ⟨K,⟨fun p h => (hP _).mp ((read _).mp h).1,?_⟩,fun p h => ((read _).mp h).2⟩
  intro p pv
  by_cases t : ∃ q, Below V P q p ∧ Clash V P f A B q a
  · obtain ⟨q,qp,h⟩ := t
    exact ⟨q,(read q).mpr ⟨qp.1,.inl h⟩,qp.2.2⟩
  · exact ⟨p,(read p).mpr ⟨(hP _).mpr pv,.inr (fun q qp h => t ⟨q,qp,h⟩)⟩,fun _ q => q⟩

private theorem internal_below_trans {P a b c : V.obj} (ab : Below V P a b) (bc : Below V P b c) :
    Below V P a c := ⟨ab.1,bc.2.1,fun x h => ab.2.2 x (bc.2.2 x h)⟩

private theorem ground_fiber_count
    (cover : TransitiveCover V) {P f A B p a r : V.obj}
    (hP : ∀ q, V.mem q P ↔ V.AddCondition q)
    (free : ∀ q, Below V P q p → ¬ Clash V P f A B q a)
    (hr : V.Rel A B r (fun x y => ∃ q, Below V P q p ∧ EdgeAt V P f q a x y))
    (x : V.obj) (xA : V.mem x A) (D : V.obj)
    (fiber : ∀ y, V.mem y D ↔ V.mem y B ∧ V.atPair r x y) :
    V.AtMost D V.omega := by
  let pars := push P (push f (push p (push a (V.env x))))
  let test := fun (s : Nat → V.obj) => Below V (s 2) (s 1) (s 4) ∧
    EdgeAt V (s 2) (s 3) (s 1) (s 5) (s 6) (s 0)
  obtain ⟨R,rR⟩ := V.relate D P pars test
    ((dBelow V 5 1 7).both (dEdgeAt V 5 6 1 8 9 0))
  change V.Rel D P R (fun y q => Below V P q p ∧ EdgeAt V P f q a x y) at rR
  obtain ⟨l,lmap,choice⟩ := select rR (fun y hy => by
    obtain ⟨yB,ry⟩ := (fiber y).mp hy
    obtain ⟨q,qp,act⟩ := (hr.2 _ _ xA yB).mp ry
    exact ⟨q,qp.1,qp,act⟩)
  have inj : V.InjOn l D := by
    intro y z hy hz eq
    by_contra ne
    obtain ⟨b,edge⟩ := choice y hy
    obtain ⟨_,other⟩ := choice z hz
    have both : Clash V P f A B (V.app l y) a :=
      ⟨x,y,z,xA,((fiber y).mp hy).1,((fiber z).mp hz).1,ne,edge,eq.symm ▸ other⟩
    exact free _ b both
  obtain ⟨I,code⟩ := V.cut P (V.env l) (fun s => ∃ y, V.atPair (s 1) y (s 0))
    (ZFCModel.D.some (ZFCModel.D.atPair V 2 0 1))
  have read (q) : V.mem q I ↔ V.mem q P ∧ ∃ y, V.atPair l y q := code q
  have anti : GroundAntichain V I := by
    refine ⟨fun q qI => (hP _).mp ((read q).mp qI).1,?_⟩
    intro q t qI tI common
    by_contra qt
    obtain ⟨_,y,Ly⟩ := (read q).mp qI
    obtain ⟨_,z,Lz⟩ := (read t).mp tI
    have yd := (pair_domain lmap Ly).1
    have zd := (pair_domain lmap Lz).1
    have qeq := map_at lmap Ly
    have teq := map_at lmap Lz
    obtain ⟨qp,e⟩ := choice y yd
    obtain ⟨tp,e'⟩ := choice z zd
    rw [qeq] at qp e
    rw [teq] at tp e'
    obtain ⟨w,wv,wq,wt⟩ := common
    have rwq : Below V P w q := ⟨(hP _).mpr wv,qp.1,wq⟩
    have rwt : Below V P w t := ⟨(hP _).mpr wv,tp.1,wt⟩
    have yz : y ≠ z := by
      intro eq
      exact qt (qeq.symm.trans ((congrArg (V.app l) eq).trans teq))
    exact free w (internal_below_trans rwq qp)
      ⟨x,y,z,xA,((fiber y).mp yd).1,((fiber z).mp zd).1,yz,
        edge_mono cover hP rwq e,edge_mono cover hP rwt e'⟩
  have into : V.AtMost D I := by
    refine ⟨l,⟨lmap.1,?_⟩,inj⟩
    intro y hy
    obtain ⟨pP,_⟩ := choice y hy
    exact ⟨(read _).mpr ⟨pP.1,y,(lmap.2 y hy).2⟩,(lmap.2 y hy).2⟩
  exact ZFCModel.trans into (ground_build_ccc V I anti)

/-- Each fixed quotient-function graph has an actual ground covering
relation with countable fibers. A coded no-clash condition is selected
in the one original filter, and no new countability hypothesis occurs. -/
theorem concrete_countable_graph_cover (cover : TransitiveCover V) (g : GenericOnAdd F)
    {A B : V.obj} {f : g.Domain}
    (map : (cohenQuotientSets cover g).Map f (groundQuotientMap cover g A) (groundQuotientMap cover g B)) :
    ∃ r : V.obj,
      (∀ x y, V.mem x A → V.mem y B →
        (cohenQuotientSets cover g).atPair f (groundQuotientMap cover g x)
          (groundQuotientMap cover g y) → V.atPair r x y) ∧
      (∀ x, V.mem x A → ∀ D, (∀ y, V.mem y D ↔ V.mem y B ∧ V.atPair r x y) →
        V.AtMost D V.omega) := by
  let E := cohenQuotientSets cover g
  let law := concrete_cohen_val_operations cover g
  obtain ⟨a,rfl⟩ : ∃ a : V.obj, g.name a = f := Quotient.inductionOn f (fun a => ⟨a,rfl⟩)
  obtain ⟨T,prod⟩ := V.cartesian A B
  obtain ⟨U,tr,tu⟩ := cover T
  obtain ⟨C,eq⟩ := check_chart_exists V U tr
  have tC : V.mem T C.domain := eq.symm ▸ tu
  have pC (x y) (hx : V.mem x A) (hy : V.mem y B) : V.mem (V.ordered x y) C.domain :=
    C.transitive T tC _ ((prod _).mpr ⟨x,y,hx,hy,rfl⟩)
  obtain ⟨P,hP⟩ := V.poset
  have seen (x y) (hx : V.mem x A) (hy : V.mem y B) :=
    seen_edge cover g hP (pC x y hx hy) (a := a)
  obtain ⟨K,den,alt⟩ := clash_split_dense (f := C.graph) (A := A) (B := B) (a := a) hP
  obtain ⟨p,pK,pF⟩ := F.meets K den
  have sound {x y} (xy : E.atPair (g.name a) (groundQuotientMap cover g x) (groundQuotientMap cover g y)) :
      E.app (g.name a) (groundQuotientMap cover g x) = groundQuotientMap cover g y := by
    obtain ⟨z,_,eq⟩ := map.1 _ xy
    exact (law.ordered_injective eq).1 ▸ (law.ordered_injective eq).2.symm
  have free : ∀ q, Below V P q p → ¬ Clash V P C.graph A B q a := by
    rcases alt _ pK with clash|free
    · obtain ⟨x,y,z,hx,hy,hz,ne,h,j⟩ := clash
      have u := sound ((seen x y hx hy).mpr ⟨p,pF,h⟩)
      have v := sound ((seen x z hx hz).mpr ⟨p,pF,j⟩)
      exact (ne (groundQuotientMap_injective cover g (u.symm.trans v))).elim
    · exact free
  let pars := push P (push C.graph (push p (V.env a)))
  let test := fun (s : Nat → V.obj) => ∃ q, Below V (s 2) q (s 4) ∧
    EdgeAt V (s 2) (s 3) q (s 5) (s 0) (s 1)
  have code : V.D (fun s => ∃ q, Below V (s 5) q (s 7) ∧
    EdgeAt V (s 5) (s 6) q (s 8) (s 0) (s 1)) := by
    apply ZFCModel.D.some
    exact (dBelow V 6 0 8).both (dEdgeAt V 6 7 0 9 1 2)
  obtain ⟨r,hr⟩ := V.relate A B pars test code
  change V.Rel A B r (fun x y => ∃ q, Below V P q p ∧ EdgeAt V P C.graph q a x y) at hr
  refine ⟨r,?_ ,ground_fiber_count cover hP free hr⟩
  intro x y hx hy e
  obtain ⟨q,qF,hit⟩ := (seen x y hx hy).mp e
  obtain ⟨t,tF,tp,tq⟩ := F.directed p q pF qF
  have tP := (hP _).mpr (F.condition _ tF)
  exact (hr.2 x y hx hy).mpr ⟨t,⟨tP,(hP _).mpr (F.condition _ pF),tp⟩,
    edge_mono cover hP ⟨tP,(hP _).mpr (F.condition _ qF),tq⟩ hit⟩

/-- A genuine extension surjection between two checked sets yields
the corresponding ground size bound at any infinite ground cardinal
bounding the source. This uses original ground cover_bound unchanged. -/
theorem concrete_onto_ground_bound (cover : TransitiveCover V) (g : GenericOnAdd F)
    {A B k : V.obj} (hk : V.InfiniteCard k) (hA : V.AtMost A k) {f : g.Domain}
    (map : (cohenQuotientSets cover g).Map f (groundQuotientMap cover g A) (groundQuotientMap cover g B))
    (surj : (cohenQuotientSets cover g).Onto f (groundQuotientMap cover g A) (groundQuotientMap cover g B)) :
    V.AtMost B k := by
  let E := cohenQuotientSets cover g
  obtain ⟨r,hit,count⟩ := concrete_countable_graph_cover cover g map
  apply cover_bound (r := r) hk hA
  · intro y yB
    have hy := (groundQuotientMap_mem_iff cover g y B).mpr yB
    obtain ⟨x,hx,eq⟩ := surj (groundQuotientMap cover g y) hy
    obtain ⟨u,uA,rfl⟩ := (groundQuotientMap_members cover g A x).mp hx
    have hu : E.mem (groundQuotientMap cover g u) (groundQuotientMap cover g A) :=
      (groundQuotientMap_mem_iff cover g u A).mpr uA
    have pair : E.atPair f (groundQuotientMap cover g u) (groundQuotientMap cover g y) :=
      eq ▸ (map.2 (groundQuotientMap cover g u) hu).2
    exact ⟨u,uA,hit u y uA yB pair⟩
  · intro u uA D read
    have small := count u uA D read
    have sub : V.sub V.omega k := hk.2.elim (fun e => e.symm ▸ (show V.sub V.omega V.omega from fun _ h => h))
      (hk.1.1.1 _)
    exact ZFCModel.trans small (sub_bound sub)

end IU16410.CohenRealization

#print axioms IU16410.CohenRealization.concrete_check_ordered
#print axioms IU16410.CohenRealization.concrete_check_atPair
#print axioms IU16410.CohenRealization.concrete_relation_names
#print axioms IU16410.CohenRealization.concrete_countable_graph_cover
#print axioms IU16410.CohenRealization.concrete_onto_ground_bound
