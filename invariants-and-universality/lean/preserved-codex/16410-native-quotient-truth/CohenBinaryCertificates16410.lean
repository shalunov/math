import GroundCheckCoherence16410

/-! Greatest internal binary name bisimulation on the original Cohen
conditions and on one internally transitive name domain. This is a
two-name relation: neither side is assumed a check name or a realized
extension value. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

namespace IU16410.CohenRealization.BinaryNames
open IU11121.Forcing ZFCModel

def Below (V : ZFCModel.{0}) (P p q : V.obj) : Prop :=
  V.mem p P ∧ V.mem q P ∧ V.sub q p

def Reads (V : ZFCModel.{0}) (P p a x : V.obj) : Prop :=
  ∃ t, Below V P p t ∧ V.atPair x a t

def Row (V : ZFCModel.{0}) (T p a b : V.obj) : Prop :=
  V.atPair T p (V.ordered a b)

def Forward (V : ZFCModel.{0}) (P T p a b : V.obj) : Prop :=
  ∀ q x, Below V P q p → Reads V P q x a →
    ∃ r y, Below V P r q ∧ Reads V P r y b ∧ Row V T r x y

def Certified (V : ZFCModel.{0}) (P T : V.obj) : Prop :=
  ∀ p a b, V.mem p P → Row V T p a b →
    Forward V P T p a b ∧ Forward V P T p b a

variable {V : ZFCModel.{0}} {P U : V.obj}

theorem dBelow (V : ZFCModel.{0}) (P p q : Nat) :
    V.D (fun s => Below V (s P) (s p) (s q)) := by
  unfold Below
  int16410

theorem dReads (V : ZFCModel.{0}) (P p a x : Nat) :
    V.D (fun s => Reads V (s P) (s p) (s a) (s x)) := by
  unfold Reads
  apply D.some
  exact (dBelow V (P+1) (p+1) 0).both (D.atPair V (x+1) (a+1) 0)

theorem dRow (V : ZFCModel.{0}) (T p a b : Nat) :
    V.D (fun s => Row V (s T) (s p) (s a) (s b)) := by
  have h : V.D (fun s => ∃ x, x = V.ordered (s a) (s b) ∧ V.atPair (s T) (s p) x) := by
    apply D.some
    exact (D.orderedEq V 0 (a+1) (b+1)).both (D.atPair V (T+1) (p+1) 0)
  exact h.congr fun _ => ⟨fun ⟨_,rfl,h⟩ => h,fun h => ⟨_,rfl,h⟩⟩

theorem dForward (V : ZFCModel.{0}) (P T p a b : Nat) :
    V.D (fun s => Forward V (s P) (s T) (s p) (s a) (s b)) := by
  unfold Forward
  apply D.every
  apply D.every
  apply D.imp (dBelow V (P+2) 1 (p+2))
  apply D.imp (dReads V (P+2) 1 0 (a+2))
  apply D.some
  apply D.some
  exact (dBelow V (P+4) 1 3).both ((dReads V (P+4) 1 0 (b+4)).both (dRow V (T+4) 1 2 0))

theorem dCertified (V : ZFCModel.{0}) (P T : Nat) :
    V.D (fun s => Certified V (s P) (s T)) := by
  unfold Certified
  apply D.every
  apply D.every
  apply D.every
  exact (D.atom V 2 (P+3)).imp
    ((dRow V (T+3) 2 1 0).imp ((dForward V (P+3) (T+3) 2 1 0).both
      (dForward V (P+3) (T+3) 2 0 1)))

theorem forward_mono {T S p a b : V.obj} (h : V.sub T S) (f : Forward V P T p a b) :
    Forward V P S p a b := by
  intro q x l e
  obtain ⟨r,y,rl,ey,row⟩ := f q x l e
  exact ⟨r,y,rl,ey,h _ row⟩

theorem below_iff (hP : ∀ q, V.mem q P ↔ V.AddCondition q) (p q : V.obj) :
    Below V P p q ↔ IU11121.Forcing.Refines (addOrder V) p q :=
  and_congr (hP p) (and_congr (hP q) Iff.rfl)

theorem reads_iff (hP : ∀ q, V.mem q P ↔ V.AddCondition q) (p a x : V.obj) :
    Reads V P p a x ↔ Entry (addOrder V) p a x :=
  exists_congr fun t => and_congr (below_iff hP p t) Iff.rfl

theorem certified_iff (hP : ∀ q, V.mem q P ↔ V.AddCondition q) (T : V.obj) :
    Certified V P T ↔ Certificate (addOrder V) T := by
  have fwd (p a b : V.obj) : Forward V P T p a b ↔
      IU11121.Forcing.Forward (addOrder V) (Triples (addOrder V) T) p a b := by
    constructor
    · intro h q x l e
      obtain ⟨r,y,rl,ey,row⟩ := h q x ((below_iff hP _ _).mpr l) ((reads_iff hP _ _ _).mpr e)
      exact ⟨r,y,(below_iff hP _ _).mp rl,(reads_iff hP _ _ _).mp ey,⟨(hP _).mp rl.1,row⟩⟩
    · intro h q x l e
      obtain ⟨r,y,rl,ey,row⟩ := h q x ((below_iff hP _ _).mp l) ((reads_iff hP _ _ _).mp e)
      exact ⟨r,y,(below_iff hP _ _).mpr rl,(reads_iff hP _ _ _).mpr ey,row.2⟩
  constructor
  · intro h p a b row
    have g := h _ _ _ ((hP _).mpr row.1) row.2
    exact ⟨(fwd _ _ _).mp g.1,(fwd _ _ _).mp g.2⟩
  · intro h p a b hp row
    have g := h _ _ _ ⟨(hP _).mp hp,row⟩
    exact ⟨(fwd _ _ _).mpr g.1,(fwd _ _ _).mpr g.2⟩

/-- The comparison data are on one actual ground set of ordered triples. -/
structure MaxCertificate (V : ZFCModel.{0}) (P U S : V.obj) : Prop where
  bounded : V.sub S U
  certified : Certified V P S
  greatest : ∀ T, V.sub T U → Certified V P T → V.sub T S
  fixed : ∀ p a b, V.mem p P → Row V U p a b →
    (Row V S p a b ↔ Forward V P S p a b ∧ Forward V P S p b a)

theorem greatest_certificate (V : ZFCModel.{0}) (P U : V.obj) :
    ∃ S, MaxCertificate V P U S := by
  have fd : V.D (fun s => ∃ T, V.sub T (s 2) ∧ Certified V (s 1) T ∧ V.mem (s 0) T) := by
    apply D.some
    exact (D.sub V 0 3).both ((dCertified V 2 0).both (D.atom V 1 0))
  obtain ⟨S,hS⟩ := V.cut U (push P (V.env U)) _ fd
  have read (x : V.obj) : V.mem x S ↔ V.mem x U ∧
      ∃ T, V.sub T U ∧ Certified V P T ∧ V.mem x T := hS x
  have bound : V.sub S U := fun x hx => ((read x).mp hx).1
  have max (T) (le : V.sub T U) (hT : Certified V P T) : V.sub T S :=
    fun x hx => (read x).mpr ⟨le _ hx,T,le,hT,hx⟩
  have cert : Certified V P S := by
    intro p a b hp row
    obtain ⟨_,T,le,hT,hrow⟩ := (read _).mp row
    have f := hT p a b hp hrow
    exact ⟨forward_mono (max T le hT) f.1,forward_mono (max T le hT) f.2⟩
  refine ⟨S,⟨bound,cert,max,?_⟩⟩
  intro p a b hp allowed
  refine ⟨cert _ _ _ hp,?_⟩
  intro f
  let T := adjoin V S (V.ordered p (V.ordered a b))
  have bounds : V.sub T U := by
    intro x hx
    exact ((adjoin_iff V _ _ _).mp hx).elim (bound x) (fun e => e.symm ▸ allowed)
  have grow : V.sub S T := fun x hx => (adjoin_iff V _ _ _).mpr (.inl hx)
  have certT : Certified V P T := by
    intro q x y hq row
    rcases (adjoin_iff V _ _ _).mp row with old|e
    · have w := cert q x y hq old
      exact ⟨forward_mono grow w.1,forward_mono grow w.2⟩
    · obtain ⟨eq,es⟩ := ordered_inj e
      obtain ⟨ex,ey⟩ := ordered_inj es
      subst q x y
      exact ⟨forward_mono grow f.1,forward_mono grow f.2⟩
  exact max T bounds certT _ ((adjoin_iff V _ _ _).mpr (.inr rfl))

structure Room (V : ZFCModel.{0}) where
  domain : V.obj
  conditions : V.obj
  space : V.obj
  transitive : V.isTrans domain
  poset : ∀ q, V.mem q conditions ↔ V.AddCondition q
  room : ∀ p a b, Row V space p a b ↔ V.mem p conditions ∧ V.mem a domain ∧ V.mem b domain

theorem room_exists (V : ZFCModel.{0}) (D : V.obj) (hD : V.isTrans D) :
    ∃ R : Room V, R.domain = D := by
  obtain ⟨P,hP⟩ := V.poset
  obtain ⟨W,hW⟩ := V.cartesian D D
  obtain ⟨U,hU⟩ := V.cartesian P W
  have prodShape {A B C : V.obj} (h : V.Product A B C) (x y : V.obj) :
      V.atPair C x y ↔ V.mem x A ∧ V.mem y B := by
    refine (h _).trans ⟨?_,fun ⟨hx,hy⟩ => ⟨x,y,hx,hy,rfl⟩⟩
    rintro ⟨a,b,ha,hb,e⟩
    obtain ⟨rfl,rfl⟩ := ordered_inj e
    exact ⟨ha,hb⟩
  exact ⟨⟨D,P,U,hD,hP,fun p a b => (prodShape hU _ _).trans (and_congr_right fun _ => prodShape hW a b)⟩,rfl⟩

theorem Room.child (R : Room V) {p a x : V.obj} (hx : V.mem x R.domain)
    (h : Reads V R.conditions p a x) : V.mem a R.domain := by
  obtain ⟨t,_,e⟩ := h
  have one := R.transitive _ hx _ e
  have two := R.transitive _ one _ ((V.laws.pair_spec _ _ _).mpr (.inl rfl))
  exact R.transitive _ two _ ((V.laws.pair_spec _ _ _).mpr (.inl rfl))

end IU16410.CohenRealization.BinaryNames

#print axioms IU16410.CohenRealization.BinaryNames.greatest_certificate
#print axioms IU16410.CohenRealization.BinaryNames.room_exists
#print axioms IU16410.CohenRealization.BinaryNames.certified_iff
