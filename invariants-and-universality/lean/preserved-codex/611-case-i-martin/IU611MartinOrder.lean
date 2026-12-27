import IU611MartinCone

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2500000
set_option maxRecDepth 4096
open IU16410
noncomputable section
namespace IU611.Martin
universe u
open IU611.L
variable {M : Sets.{u}} [z : ZF M] {α : Type u} {E : Context M α}
variable {a b c d e f g h i j k l m n p q r s t v w x y B : M.obj}

/- Comparisons use actual graphs in the structure. The common bound
on the target ordinals is only needed when forming the full product. -/

def Rep (M : Sets.{u}) (d f : M.obj) :=
  GraphOn M f d ∧ ∀ i, M.mem i d → M.Ordinal (M.app f i)

omit z in
theorem repOfMap (o : M.Ordinal a) (m : M.Map f d a) : Rep M d f :=
  ⟨graph m,fun _ h => memberOrd o (m.2 _ h).1⟩

def Coincide (M : Sets.{u}) (f g i : M.obj) :=
  ∃ u, M.atPair f i u ∧ M.atPair g i u

def PriorAt (M : Sets.{u}) (f g i : M.obj) :=
  ∃ u v, M.atPair f i u ∧ M.atPair g i v ∧ M.mem u v

def Same (M : Sets.{u}) [ZF M] (f g : M.obj) := Large M (Coincide M f g)
def Below (M : Sets.{u}) [ZF M] (f g : M.obj) := Large M (PriorAt M f g)

theorem sameD {f g : α → M.obj} (hf : E.V f) (hg : E.V g) :
    D E (fun t => Same M (f t) (g t)) := by
  simp only [Same,largeIff,BaseAt,Coincide,Baire]
  repeat' coneStep

theorem belowD {f g : α → M.obj} (hf : E.V f) (hg : E.V g) :
    D E (fun t => Below M (f t) (g t)) := by
  simp only [Below,largeIff,BaseAt,PriorAt,Baire]
  repeat' coneStep

variable {u : M.obj}

theorem coincidence (h : Rep M d f) (k : Rep M d g) (hi : M.mem i d) :
    Coincide M f g i ↔ M.app f i = M.app g i := by
  constructor
  · rintro ⟨_,l,r⟩
    exact (val h.1 l).2.symm.trans (val k.1 r).2
  exact fun e => ⟨_,h.1.2 _ hi,e.symm ▸ k.1.2 _ hi⟩

theorem earlier (h : Rep M d f) (k : Rep M d g) (hi : M.mem i d) :
    PriorAt M f g i ↔ M.mem (M.app f i) (M.app g i) := by
  constructor
  · rintro ⟨_,_,l,r,e⟩
    rwa [(val h.1 l).2,(val k.1 r).2] at e
  exact fun e => ⟨_,_,h.1.2 _ hi,k.1.2 _ hi,e⟩

theorem compare (ad : AD M) (hd : Degrees M d) (h : Rep M d f) (k : Rep M d g) :
    Same M f g ∨ Below M f g ∨ Below M g f := by
  rcases dichotomy (P:=Coincide M f g) ad
      (by apply D.unary;unfold Coincide;repeat' foStep) with s|s
  · exact .inl s
  rcases dichotomy (P:=PriorAt M f g) ad
      (by apply D.unary;unfold PriorAt;repeat' foStep) with l|l
  · exact .inr (.inl l)
  right;right
  apply (s.meet l).mp
  intro r z
  have hr := hd.mem r
  apply (earlier k h hr).mpr
  exact ((ordinalCompare (h.2 _ hr) (k.2 _ hr)).resolve_left
    (fun e => z.1 ((coincidence h k hr).mpr e))).resolve_left (fun e => z.2 ((earlier h k hr).mpr e))

theorem Same.refl (hd : Degrees M d) (h : Rep M d f) : Same M f f :=
  everywhere fun r => (coincidence h h (hd.mem r)).mpr rfl

theorem Same.symm (s : Same M f g) : Same M g f :=
  Large.mp s fun _ ⟨i,p,q⟩ => ⟨i,q,p⟩

theorem Same.trans (k : Rep M d g) (s : Same M f g) (t : Same M g h) : Same M f h := by
  apply (Large.meet s t).mp
  rintro _ ⟨⟨i,p,q⟩,j,r,v⟩
  obtain rfl := (val k.1 q).2.trans (val k.1 r).2.symm
  exact ⟨_,p,v⟩

theorem Below.swap (m : Rep M d f) (n : Rep M d g)
    (e : Same M f h) (u : Same M g k) (l : Below M f g) : Below M h k := by
  apply (Large.meet (Large.meet e u) l).mp
  rintro _ ⟨⟨⟨_,p,q⟩,_,r,s⟩,_,_,a,b,c⟩
  obtain rfl := (val m.1 p).2.trans (val m.1 a).2.symm
  obtain rfl := (val n.1 r).2.trans (val n.1 b).2.symm
  exact ⟨_,_,q,s,c⟩

theorem Below.trans (hd : Degrees M d) (a : Rep M d f) (b : Rep M d g) (c : Rep M d h)
    (s : Below M f g) (t : Below M g h) : Below M f h := by
  apply (Large.meet s t).mp
  intro r u
  have v := hd.mem r
  exact (earlier a c v).mpr ((c.2 _ v).1 _ ((earlier b c v).mp u.2) _ ((earlier a b v).mp u.1))

theorem belowIrrefl (hd : Degrees M d) (h : Rep M d f) : ¬ Below M f f := by
  intro l
  obtain ⟨r,u⟩ := Large.point l
  exact irreflexive _ ((earlier h h (hd.mem r)).mp u)

theorem noDescending (ad : AD M) (hd : Degrees M d) (m : GraphOn M s M.omega)
    (all : ∀ n, M.mem n M.omega → Rep M d (M.app s n))
    (step : ∀ n, M.mem n M.omega → Below M (M.app s (M.succ n)) (M.app s n)) : False := by
  let U := fun n i => ∃ j f g, j = M.succ n ∧ M.atPair s j f ∧ M.atPair s n g ∧ PriorAt M f g i
  have defU : DefRel M U := by apply D.binary;unfold U PriorAt;repeat' foStep
  have cones : ∀ n, M.mem n M.omega → Large M (U n) := by
    intro n hn
    exact Large.mp (step n hn) fun _ p =>
      ⟨_,_,_,rfl,m.2 _ (z.infinity.1.2 _ hn),m.2 _ hn,p⟩
  obtain ⟨r,hr⟩ := (countableMeet ad defU cones).point
  let i := IU823FO.degree r
  have hi := hd.mem r
  have down (n) (hn : M.mem n M.omega) :
      M.mem (M.app (M.app s (M.succ n)) i) (M.app (M.app s n) i) := by
    obtain ⟨_,_,_,rfl,p,q,l⟩ := hr _ hn
    rw [(val m p).2,(val m q).2] at l
    exact (earlier (all _ (z.infinity.1.2 _ hn)) (all _ hn) hi).mp l
  let R := fun n y => ∃ f, M.atPair s n f ∧ M.atPair f i y
  have eq (n) (hn : M.mem n M.omega) (y) : R n y ↔ y = M.app (M.app s n) i := by
    constructor
    · rintro ⟨_,p,q⟩
      rw [(val m p).2] at q
      exact (val (all _ hn).1 q).2
    rintro rfl
    exact ⟨_,m.2 _ hn,(all _ hn).1.2 _ hi⟩
  obtain ⟨a,ha⟩ := replace M.omega (R:=R) (by unfold R;repeat' foStep)
    (fun n hn => ⟨_,(eq _ hn _).mpr rfl,fun _ => (eq _ hn _).mp⟩)
  have mem (n) (hn : M.mem n M.omega) : M.mem (M.app (M.app s n) i) a :=
    (ha _).mpr ⟨_,hn,(eq _ hn _).mpr rfl⟩
  have ne : a ≠ M.empty := fun h => z.empty_spec _ (h ▸ mem _ z.infinity.1.1)
  obtain ⟨x,hx,low⟩ := z.foundation _ ne
  obtain ⟨n,hn,k⟩ := (ha x).mp hx
  rw [(eq _ hn _).mp k] at low
  exact low _ (down _ hn) (mem _ (z.infinity.1.2 _ hn))

end IU611.Martin
