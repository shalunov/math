import IU611TruthOperations

/-! Substitution for arbitrary internally coded formulas. Induction is by
internal derivability, with a definable invariant for all changes of index. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1400000
set_option maxRecDepth 4096

open IU16410
namespace IU611.L
universe u
variable {M : Sets.{u}} {α : Type u} {E : Context M α}
variable [z : ZF M] {a b c d e f g h i j k l m n p q r s t v w x y : M.obj}

def Movable (M : Sets.{u}) (a b v : M.obj) :=
  ∀ g, M.Map g M.omega M.omega → ∃ w, Truth M a b w ∧
    ∀ s t, M.mem s b → M.mem t b → Matching M g s t → (M.mem s v ↔ M.mem t w)

theorem D.movable {a b v : α → M.obj} (ha : E.V a) (hb : E.V b) (hv : E.V v) :
    D E (fun x => Movable M (a x) (b x) (v x)) := by
  unfold Movable Matching
  repeat' first | apply D.truth | apply D.pull | foStep

theorem Atom.movable (hb : Stacks M a b) (h : Atom M b p v) : Movable M a b v := by
  intro g mg
  rcases h with ⟨_,rfl⟩|⟨i,j,hi,hj,⟨_,e⟩|⟨_,e⟩⟩
  · exact ⟨_,truthFalse ..,fun _ _ _ _ _ =>
      iff_of_false (z.empty_spec _) (z.empty_spec _)⟩
  · obtain ⟨_,w,k⟩ := atomicEq hb (mg.2 _ hi).1 (mg.2 _ hj).1
    refine ⟨_,w,fun s t hs ht q => ?_⟩
    have ms := (hb _).mp hs
    have u := (pull_iff mg ms ((hb _).mp ht)).mpr q
    rw [e,and_iff_right hs,k _ ht,←u _ hi,←u _ hj]
    constructor
    · rintro ⟨_,l,m⟩
      exact (val (graph ms) l).2.symm.trans (val (graph ms) m).2
    intro eq
    exact ⟨_,(ms.2 _ hi).2,eq.symm ▸ (ms.2 _ hj).2⟩
  obtain ⟨_,w,k⟩ := atomicMem hb (mg.2 _ hi).1 (mg.2 _ hj).1
  refine ⟨_,w,fun s t hs ht q => ?_⟩
  have ms := (hb _).mp hs
  have u := (pull_iff mg ms ((hb _).mp ht)).mpr q
  rw [e,and_iff_right hs,k _ ht,←u _ hi,←u _ hj]
  constructor
  · rintro ⟨_,_,l,m,r⟩
    rw [(val (graph ms) l).2,(val (graph ms) m).2] at r
    exact r
  exact fun r => ⟨_,_,(ms.2 _ hi).2,(ms.2 _ hj).2,r⟩

theorem Movable.bind (hb : Stacks M a b) (h : Movable M a b v)
    (k : ForallN M a b p w q v) : Movable M a b w := by
  intro g mg
  obtain ⟨l,ml,hl⟩ := liftExists mg
  obtain ⟨_,u,e⟩ := h _ ml
  obtain ⟨_,m,r⟩ := u.all
  refine ⟨_,m,fun s t hs ht p => ?_⟩
  have ms := (hb _).mp hs
  have mt := (hb _).mp ht
  have y := (pull_iff mg ms mt).mpr p
  rw [k.2,and_iff_right hs,r _ ht]
  constructor
  · intro all x hx w hw pw
    obtain ⟨_,mv,pv⟩ := prepend ms hx
    have mw := (hb _).mp hw
    have hv := (hb _).mpr mv
    exact (e _ _ hv hw ((pull_iff ml mv mw).mp
      (y.lift mg hl ms mt mv mw pv pw))).mp (all _ hx _ hv pv)
  intro all x hx v hv pv
  obtain ⟨_,mw,pw⟩ := prepend mt hx
  have mv := (hb _).mp hv
  have hw := (hb _).mpr mw
  exact (e _ _ hv hw ((pull_iff ml mv mw).mp
    (y.lift mg hl ms mt mv mw pv pw))).mpr (all _ hx _ hw pw)

theorem Truth.reindex (hb : Stacks M a b) (h : Truth M a b v)
    (mg : M.Map g M.omega M.omega) :
    ∃ w, Truth M a b w ∧ ∀ s t, M.mem s b → M.mem t b → Pull M g s t →
      (M.mem s v ↔ M.mem t w) := by
  have d : DefRel M (fun _ w => Movable M a b w) := by
    apply D.binary;apply D.movable <;> fo
  obtain ⟨_,k⟩ := h
  have shift : Movable M a b v := by
    apply k.induction d
    intro t i j l ih
    rcases l with r|⟨_,_,_,_,e,u,_,w⟩|⟨_,_,e,w⟩
    · exact r.movable hb
    · intro r mr
      obtain ⟨_,p,q⟩ := ih _ _ e _ mr
      obtain ⟨_,f,l⟩ := ih _ _ u _ mr
      obtain ⟨_,v,a⟩ := p.imp f
      refine ⟨_,v,fun s t hs ht z => ?_⟩
      rw [a _ ht,w,and_iff_right hs,q _ _ hs ht z,l _ _ hs ht z]
    exact Movable.bind hb (ih _ _ e) w
  obtain ⟨_,m,e⟩ := shift _ mg
  exact ⟨_,m,fun s t hs ht q =>
    e _ _ hs ht ((pull_iff mg ((hb _).mp hs) ((hb _).mp ht)).mp q)⟩

end IU611.L
