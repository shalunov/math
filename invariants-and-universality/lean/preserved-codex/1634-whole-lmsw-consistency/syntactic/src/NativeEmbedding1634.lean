import NativeCheck1634

/-! Ground embedding determined by one actual filter condition. The
reflection proof uses internal induction on the definable certificate
relation, not external induction on the possibly ill-founded sets. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3000000
noncomputable section
namespace IU1634.Native
open IU16410 (ZFCModel ordered_inj)
open IU16410.ZFCModel IU11121.Forcing
variable {V : ZFCModel.{0}} {P : Poset V} {G : Set V.obj}
  {o p x y u t : V.obj}

def canon (V : ZFCModel.{0}) (o x : V.obj) := (check_exists o x).choose
theorem canon_spec (o x : V.obj) : Checks V o x (canon V o x) := (check_exists o x).choose_spec

theorem canonDF {X : Type} {C : V.Ctx X} {f : X → V.obj} (o : V.obj) (i : DF C f) :
    DF C (fun u => canon V o (f u)) := by
  apply DF.graph
  exact (checksDP o i.up (DF.here _)).congr fun _ =>
    ⟨fun m => check_unique m (canon_spec _ _),fun h => h.symm ▸ canon_spec _ _⟩

theorem canon_entries (o x u t : V.obj) :
    V.atPair (canon V o x) u t ↔ t = o ∧ ∃ y, V.mem y x ∧ canon V o y = u := by
  obtain ⟨H,h,a⟩ := canon_spec o x
  rw [IU16410.Sets.atPair,(h _ _ a).2]
  constructor
  · rintro ⟨y,v,m,k,e⟩
    obtain ⟨rfl,rfl⟩ := ordered_inj (M:=V) e
    exact ⟨rfl,y,m,check_unique (canon_spec _ _) ⟨H,h,k⟩⟩
  · rintro ⟨rfl,y,m,rfl⟩
    obtain ⟨v,r⟩ := (h _ _ a).1 y m
    have eq := check_unique (canon_spec _ _) (show Checks V t y v from ⟨H,h,r⟩)
    exact ⟨y,v,m,r,congrArg (fun w => V.ordered w _) eq⟩

theorem canon_entry (l : Refines P p o) (h : V.mem y x) :
    Entry P p (canon V o y) (canon V o x) :=
  ⟨o,l,(canon_entries _ _ _ _).mpr ⟨rfl,y,h,rfl⟩⟩

theorem canon_reflect (c : Coded V P) (o : V.obj) :
    ∀ x y p, Refines P p o → Linked P p (canon V o x) (canon V o y) → x = y := by
  let R := fun i => ∀ j p, Refines P p o →
    Linked P p (canon V o i) (canon V o j) → i = j
  have d : DP (singleC V) R := by
    apply DP.every
    apply DP.every
    apply DP.imp (refinesDP c (DF.here _) (DF.const _ o))
    apply DP.imp (linkDP c (DF.here _) (canonDF o (DF.input _).up.up)
      (canonDF o (DF.here _).up))
    slots1634
  apply all_induction R d
  intro i ih j q l r
  apply V.laws.ext
  intro a
  constructor
  · intro h
    obtain ⟨w,b,k,⟨t,_,e⟩,u⟩ := r.step.1 q _ (self l.1) (canon_entry l h)
    obtain ⟨_,b',m,eq⟩ := (canon_entries _ _ _ _).mp e
    subst b
    exact (ih a h b' w (k.trans l) u).symm ▸ m
  · intro h
    obtain ⟨w,b,k,⟨t,_,e⟩,u⟩ := r.step.2 q _ (self l.1) (canon_entry l h)
    obtain ⟨_,b',m,eq⟩ := (canon_entries _ _ _ _).mp e
    subst b
    exact (ih b' m a w (k.trans l) (u.sym c)) ▸ m

def inc (g : Generic P G) (o x : V.obj) := g.name (canon V o x)

theorem inc_injective (c : Coded V P) (g : Generic P G) (h : o ∈ G) :
    Function.Injective (inc g o) := by
  intro x y e
  obtain ⟨p,hp,m⟩ := g.name_eq.mp e
  obtain ⟨q,_,i,j⟩ := g.directed p hp o h
  exact canon_reflect c o x y q j ((link_iff c).mpr ⟨i.1,m.mono i⟩)

theorem inc_members (g : Generic P G) (h : o ∈ G) (x : V.obj) (y : g.Domain) :
    g.mem y (inc g o x) ↔ ∃ z, V.mem z x ∧ inc g o z = y := by
  rw [inc,g.members]
  constructor
  · rintro ⟨u,t,_,m,rfl⟩
    obtain ⟨_,z,k,rfl⟩ := (canon_entries _ _ _ _).mp m
    exact ⟨z,k,rfl⟩
  · rintro ⟨z,k,rfl⟩
    exact ⟨_,o,h,(canon_entries _ _ _ _).mpr ⟨rfl,z,k,rfl⟩,rfl⟩

theorem inc_mem (c : Coded V P) (g : Generic P G) (h : o ∈ G) (x y : V.obj) :
    g.mem (inc g o x) (inc g o y) ↔ V.mem x y := by
  rw [inc_members g h]
  constructor
  · rintro ⟨z,k,e⟩
    exact inc_injective c g h e ▸ k
  · exact fun k => ⟨x,k,rfl⟩

theorem inc_ordinal (c : Coded V P) (g : Generic P G) (h : o ∈ G)
    (w a b k : g.Domain) (e : V.Ordinal x) :
    (operations c g w a b k).Ordinal (inc g o x) := by
  let E := operations c g w a b k
  have tr {t : V.obj} (u : V.isTrans t) : E.isTrans (inc g o t) := by
    intro i hi j hj
    obtain ⟨i,mi,rfl⟩ := (inc_members g h _ _).mp hi
    obtain ⟨j,mj,rfl⟩ := (inc_members g h _ _).mp hj
    exact (inc_mem c g h _ _).mpr (u _ mi _ mj)
  refine ⟨tr e.1,?_,?_⟩
  · intro i hi
    obtain ⟨i,mi,rfl⟩ := (inc_members g h _ _).mp hi
    exact tr (e.2.1 _ mi)
  · intro i j hi hj
    obtain ⟨i,mi,rfl⟩ := (inc_members g h _ _).mp hi
    obtain ⟨j,mj,rfl⟩ := (inc_members g h _ _).mp hj
    rcases e.2.2 _ _ mi mj with rfl|r|r
    · exact .inl rfl
    · exact .inr (.inl ((inc_mem c g h _ _).mpr r))
    · exact .inr (.inr ((inc_mem c g h _ _).mpr r))

end IU1634.Native
