import CohenBinaryCertificates16410

/-! Matching of actual name representatives is exactly the greatest
internally coded binary bisimulation on any transitive domain containing
the two names. Intermediate names in a Matches.chain may lie outside
that domain: compare in a larger transitive room, then restrict back. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1800000

namespace IU16410.CohenRealization.BinaryNames
open IU11121.Forcing ZFCModel
variable {V : ZFCModel.{0}}

theorem Below.trans {P p q r : V.obj} (h : Below V P p q) (k : Below V P q r) :
    Below V P p r := ⟨h.1,k.2.1,fun z hz => h.2.2 z (k.2.2 z hz)⟩

theorem Below.self {P p : V.obj} (hp : V.mem p P) : Below V P p p :=
  ⟨hp,hp,fun _ h => h⟩

namespace Room
variable (R : Room V) {S : V.obj} (M : MaxCertificate V R.conditions R.space S)
include M

theorem absorb {T p a b : V.obj} (hT : Certified V R.conditions T) (hp : V.mem p R.conditions)
    (ha : V.mem a R.domain) (hb : V.mem b R.domain) (h : Row V T p a b) : Row V S p a b := by
  obtain ⟨W,hW⟩ := V.cut R.space (V.env T) _ (D.atom V 0 1)
  have entry (z : V.obj) : V.mem z W ↔ V.mem z R.space ∧ V.mem z T := hW z
  have le : V.sub W R.space := fun z hz => ((entry z).mp hz).1
  have cert : Certified V R.conditions W := by
    intro q u v hq huv
    have hu := (R.room _ _ _).mp (le _ huv)
    have old : Row V T q u v := ((entry _).mp huv).2
    have forward {x y : V.obj} (hx : V.mem x R.domain) (hy : V.mem y R.domain)
        (step : Forward V R.conditions T q x y) : Forward V R.conditions W q x y := by
      intro r a l e
      obtain ⟨s,b,sl,eb,row⟩ := step r a l e
      exact ⟨s,b,sl,eb,(entry _).mpr ⟨(R.room _ _ _).mpr ⟨sl.1,R.child hx e,R.child hy eb⟩,row⟩⟩
    obtain ⟨f,g⟩ := hT _ _ _ hq old
    exact ⟨forward hu.2.1 hu.2.2 f,forward hu.2.2 hu.2.1 g⟩
  exact M.greatest W le cert _ ((entry _).mpr ⟨(R.room _ _ _).mpr ⟨hp,ha,hb⟩,h⟩)

theorem refl {p a : V.obj} (hp : V.mem p R.conditions) (ha : V.mem a R.domain) :
    Row V S p a a := by
  have formula : V.D (fun s => ∃ q x, s 0 = V.ordered q (V.ordered x x)) := by
    apply D.some
    apply D.some
    have fd : V.D (fun s => ∃ y, y = V.ordered (s 0) (s 0) ∧ s 2 = V.ordered (s 1) y) := by int16410
    exact fd.congr (fun _ => ⟨fun ⟨_,rfl,e⟩ => e,fun e => ⟨_,rfl,e⟩⟩)
  obtain ⟨T,hT⟩ := V.cut R.space (V.env S) _ formula
  have entry (q x y : V.obj) : Row V T q x y ↔ Row V R.space q x y ∧ x = y := by
    refine (hT _).trans (and_congr_right fun _ => ?_)
    constructor
    · rintro ⟨r,z,e⟩
      obtain ⟨_,h⟩ := ordered_inj e
      obtain ⟨l,r⟩ := ordered_inj h
      exact l.trans r.symm
    · rintro rfl
      exact ⟨q,x,rfl⟩
  have cert : Certified V R.conditions T := by
    intro q x y hq h
    obtain ⟨hW,rfl⟩ := (entry q x y).mp h
    have hx := ((R.room _ _ _).mp hW).2.1
    have f : Forward V R.conditions T q x x := by
      intro r z l e
      exact ⟨r,z,Below.self l.1,e,(entry _ _ _).mpr ⟨(R.room _ _ _).mpr
        ⟨l.1,R.child hx e,R.child hx e⟩,rfl⟩⟩
    exact ⟨f,f⟩
  exact R.absorb M cert hp ha ha ((entry _ _ _).mpr ⟨(R.room _ _ _).mpr ⟨hp,ha,ha⟩,rfl⟩)

theorem symm {p a b : V.obj} (h : Row V S p a b) : Row V S p b a := by
  obtain ⟨hp,ha,hb⟩ := (R.room _ _ _).mp (M.bounded _ h)
  exact (M.fixed p b a hp ((R.room _ _ _).mpr ⟨hp,hb,ha⟩)).mpr (M.certified _ _ _ hp h).symm

theorem down {p q a b : V.obj} (h : Row V S p a b) (l : Below V R.conditions q p) :
    Row V S q a b := by
  have fd : V.D (fun s => ∃ p a b r, s 0 = V.ordered p (V.ordered a b) ∧
      Below V (s 1) p r ∧ Row V (s 2) r a b) := by
    apply D.some
    apply D.some
    apply D.some
    apply D.some
    have eq : V.D (fun s => ∃ u, u = V.ordered (s 2) (s 1) ∧ s 4 = V.ordered (s 3) u) := by int16410
    have eq' := eq.congr (Q := fun s => s 4 = V.ordered (s 3) (V.ordered (s 2) (s 1)))
      (fun _ => ⟨fun ⟨_,rfl,e⟩ => e,fun e => ⟨_,rfl,e⟩⟩)
    exact eq'.both ((dBelow V 5 3 0).both (dRow V 6 0 2 1))
  obtain ⟨T,hT⟩ := V.cut R.space (push R.conditions (V.env S)) _ fd
  have entry (p a b : V.obj) : Row V T p a b ↔
      Row V R.space p a b ∧ ∃ r, Below V R.conditions p r ∧ Row V S r a b := by
    refine (hT _).trans (and_congr_right fun _ => ?_)
    constructor
    · rintro ⟨q,u,v,r,e,rl,row⟩
      obtain ⟨rfl,eq⟩ := ordered_inj e
      obtain ⟨rfl,rfl⟩ := ordered_inj eq
      exact ⟨r,rl,row⟩
    · rintro ⟨r,rl,row⟩
      exact ⟨p,a,b,r,rfl,rl,row⟩
  have cert : Certified V R.conditions T := by
    intro r u v hr row
    obtain ⟨scope,s,sl,old⟩ := (entry r u v).mp row
    obtain ⟨_,hu,hv⟩ := (R.room _ _ _).mp scope
    have lift {x y : V.obj} (hx : V.mem x R.domain) (hy : V.mem y R.domain)
        (f : Forward V R.conditions S s x y) : Forward V R.conditions T r x y := by
      intro q z ql ez
      obtain ⟨w,k,wl,ek,old⟩ := f q z (ql.trans sl) ez
      exact ⟨w,k,wl,ek,(entry _ _ _).mpr ⟨(R.room _ _ _).mpr ⟨wl.1,R.child hx ez,R.child hy ek⟩,
        w,Below.self wl.1,old⟩⟩
    obtain ⟨f,g⟩ := M.certified s u v sl.2.1 old
    exact ⟨lift hu hv f,lift hv hu g⟩
  obtain ⟨_,ha,hb⟩ := (R.room _ _ _).mp (M.bounded _ h)
  exact R.absorb M cert l.1 ha hb ((entry _ _ _).mpr ⟨(R.room _ _ _).mpr ⟨l.1,ha,hb⟩,p,l,h⟩)

theorem trans {p a b c : V.obj} (h : Row V S p a b) (k : Row V S p b c) :
    Row V S p a c := by
  have fd : V.D (fun s => ∃ p a b c, s 0 = V.ordered p (V.ordered a c) ∧
      Row V (s 1) p a b ∧ Row V (s 1) p b c) := by
    apply D.some
    apply D.some
    apply D.some
    apply D.some
    have eq : V.D (fun s => ∃ u, u = V.ordered (s 2) (s 0) ∧ s 4 = V.ordered (s 3) u) := by int16410
    have eq' := eq.congr (Q := fun s => s 4 = V.ordered (s 3) (V.ordered (s 2) (s 0)))
      (fun _ => ⟨fun ⟨_,rfl,e⟩ => e,fun e => ⟨_,rfl,e⟩⟩)
    exact eq'.both ((dRow V 5 3 2 1).both (dRow V 5 3 1 0))
  obtain ⟨T,hT⟩ := V.cut R.space (V.env S) _ fd
  have entry (p a c : V.obj) : Row V T p a c ↔
      Row V R.space p a c ∧ ∃ b, Row V S p a b ∧ Row V S p b c := by
    refine (hT _).trans (and_congr_right fun _ => ?_)
    constructor
    · rintro ⟨q,u,v,w,e,l,r⟩
      obtain ⟨rfl,eq⟩ := ordered_inj e
      obtain ⟨rfl,rfl⟩ := ordered_inj eq
      exact ⟨v,l,r⟩
    · rintro ⟨b,l,r⟩
      exact ⟨p,a,b,c,rfl,l,r⟩
  have fwd {p a b c : V.obj} (h1 : Row V S p a b) (h2 : Row V S p b c) :
      Forward V R.conditions T p a c := by
    intro q x l ex
    obtain ⟨r,y,rl,ey,xy⟩ := (M.certified p a b l.2.1 h1).1 q x l ex
    obtain ⟨s,z,sl,ez,yz⟩ := (M.certified p b c l.2.1 h2).1 r y (rl.trans l) ey
    have xy' := R.down M xy sl
    have hx := ((R.room _ _ _).mp (M.bounded _ xy')).2.1
    have hz := ((R.room _ _ _).mp (M.bounded _ yz)).2.2
    exact ⟨s,z,sl.trans rl,ez,(entry _ _ _).mpr ⟨(R.room _ _ _).mpr ⟨sl.1,hx,hz⟩,y,xy',yz⟩⟩
  have cert : Certified V R.conditions T := by
    intro q u w hq row
    obtain ⟨_,v,l,r⟩ := (entry _ _ _).mp row
    exact ⟨fwd l r,fwd (R.symm M r) (R.symm M l)⟩
  have ⟨hp,ha,_⟩ := (R.room _ _ _).mp (M.bounded _ h)
  have hc := ((R.room _ _ _).mp (M.bounded _ k)).2.2
  exact R.absorb M cert hp ha hc ((entry _ _ _).mpr ⟨(R.room _ _ _).mpr ⟨hp,ha,hc⟩,b,h,k⟩)

end Room

private theorem enlarge (cover : TransitiveCover V) (R : Room V) (z : V.obj) :
    ∃ Q : Room V, V.sub R.domain Q.domain ∧ V.mem z Q.domain ∧ Q.conditions = R.conditions := by
  obtain ⟨D,hD,hz⟩ := cover z
  let E := V.sUnion (V.pair R.domain D)
  have union (a) : V.mem a E ↔ V.mem a R.domain ∨ V.mem a D := by
    change V.mem a (V.sUnion (V.pair R.domain D)) ↔ _
    rw [V.laws.union_spec]
    constructor
    · rintro ⟨b,hb,ha⟩
      rcases (V.laws.pair_spec _ _ _).mp hb with e|e
      · exact .inl (e ▸ ha)
      · exact .inr (e ▸ ha)
    · rintro (h|h)
      · exact ⟨_,(V.laws.pair_spec _ _ _).mpr (.inl rfl),h⟩
      · exact ⟨_,(V.laws.pair_spec _ _ _).mpr (.inr rfl),h⟩
  have transE : V.isTrans E := by
    intro a ha b hb
    exact (union b).mpr (((union a).mp ha).elim
      (fun ha => .inl (R.transitive a ha b hb)) (fun ha => .inr (hD a ha b hb)))
  obtain ⟨Q,e⟩ := room_exists V E transE
  exact ⟨Q,fun a ha => e.symm ▸ (union a).mpr (.inl ha),e.symm ▸ (union z).mpr (.inr hz),
    V.laws.ext _ _ fun p => (Q.poset p).trans (R.poset p).symm⟩

/-- Handles arbitrary finite chains in the original equality predicate,
including chains through names outside a chosen transitive room. -/
theorem matches_to_room (cover : TransitiveCover V) {p a b : V.obj}
    (h : Matches (addOrder V) p a b) (hp : V.AddCondition p) (R : Room V)
    {S : V.obj} (M : MaxCertificate V R.conditions R.space S)
    (ha : V.mem a R.domain) (hb : V.mem b R.domain) : Row V S p a b := by
  induction h generalizing R S with
  | same => exact R.refl M ((R.poset _).mpr hp) ha
  | @coded c p q x y l cert row =>
    have raw := R.absorb M ((certified_iff R.poset c).mpr cert) ((R.poset _).mpr l.2.1) ha hb row.2
    exact R.down M raw ((below_iff R.poset _ _).mpr l)
  | flip _ ih => exact R.symm M (ih hp R M hb ha)
  | @chain p x y z l r ih jh =>
    obtain ⟨Q,le,hy,rel⟩ := enlarge cover R y
    obtain ⟨T,N⟩ := greatest_certificate V Q.conditions Q.space
    have first := ih hp Q N (le _ ha) hy
    have second := jh hp Q N hy (le _ hb)
    have cert := N.certified
    rw [rel] at cert
    exact R.absorb M cert ((R.poset _).mpr hp) ha hb (Q.trans N first second)

theorem matches_iff_room (cover : TransitiveCover V) (R : Room V) {S p a b : V.obj}
    (M : MaxCertificate V R.conditions R.space S) (hp : V.AddCondition p)
    (ha : V.mem a R.domain) (hb : V.mem b R.domain) :
    Matches (addOrder V) p a b ↔ Row V S p a b :=
  ⟨fun h => matches_to_room cover h hp R M ha hb,
    fun r => .coded (self hp) ((certified_iff R.poset S).mp M.certified) ⟨hp,r⟩⟩

end IU16410.CohenRealization.BinaryNames

#print axioms IU16410.CohenRealization.BinaryNames.Room.trans
#print axioms IU16410.CohenRealization.BinaryNames.matches_iff_room
