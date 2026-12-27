import IU611Truth

/-! Realization of the external membership syntax by internal satisfaction
tables, with all quantifiers restricted to the given stage. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 800000

open IU16410
namespace IU611.L
universe u
variable {M : Sets.{u}} {α : Type u}
variable [z : ZF M] {a b c d e f g i j x y t : M.obj}
variable {E : Context M α} {p q v w h k s : M.obj}

def Holds (M : Sets.{u}) (A : M.obj → Prop) (s : Nat → M.obj) : Formula → Prop
  | .eq i j => s i = s j
  | .mem i j => M.mem (s i) (s j)
  | .bot => False
  | .imp p q => Holds M A s p → Holds M A s q
  | .all p => ∀ x, A x → Holds M A (push x s) p

def width : Formula → Nat
  | .eq i j | .mem i j => max i j + 1
  | .bot => 0
  | .imp p q => max (width p) (width q)
  | .all p => width p - 1

omit z in
theorem finiteSupport {A : M.obj → Prop} {s t : Nat → M.obj} (p : Formula)
    (eq : ∀ i, i < width p → s i = t i) : Holds M A s p ↔ Holds M A t p := by
  induction p generalizing s t with
  | bot => rfl
  | eq i j =>
    simp only [width] at eq
    rw [Holds,Holds,eq i (by omega),eq j (by omega)]
  | mem i j =>
    simp only [width] at eq
    rw [Holds,Holds,eq i (by omega),eq j (by omega)]
  | imp p q ih jh =>
    simp only [width] at eq
    exact imp_congr (ih (fun i hi => eq _ (by omega))) (jh (fun i hi => eq _ (by omega)))
  | all p ih =>
    simp only [width] at eq
    refine forall_congr' fun x => imp_congr Iff.rfl (ih ?_)
    rintro (_|i) hi
    · rfl
    exact eq i (by omega)

def node (M : Sets.{u}) (t i j : M.obj) := M.ordered t (M.ordered i j)

def code (M : Sets.{u}) : Formula → M.obj
  | .bot => M.empty
  | .eq i j => node M M.empty (num M i) (num M j)
  | .mem i j => node M M.one (num M i) (num M j)
  | .imp p q => node M M.two (code M p) (code M q)
  | .all p => node M (M.succ M.two) (code M p) (code M p)

omit z in
theorem isNode (t i j : M.obj) : Node M (node M t i j) t i j := ⟨_,rfl,rfl⟩

theorem satisfies (hb : Stacks M a b) (φ : Formula) :
    ∃ v, Derives M a b (code M φ) v ∧
      ∀ s, M.mem s v ↔ M.mem s b ∧ Holds M (fun x => M.mem x a) (stackView M s) φ := by
  induction φ with
  | bot =>
    refine ⟨M.empty,derivesAtom (.inl ⟨rfl,rfl⟩),fun s => ?_⟩
    exact iff_of_false (z.empty_spec _) (fun h => h.2)
  | eq i j =>
    obtain ⟨v,hv⟩ := separate b (P := fun s =>
      ∃ x, M.atPair s (num M i) x ∧ M.atPair s (num M j) x) (by fo)
    refine ⟨v,derivesAtom (.inr ⟨_,_,numMem M i,numMem M j,.inl ⟨isNode ..,hv⟩⟩),
      fun s => (hv s).trans (and_congr_right fun hs => ?_)⟩
    have hm := (hb _).mp hs
    constructor
    · rintro ⟨x,h,k⟩
      exact (val (graph hm) h).2.symm.trans (val (graph hm) k).2
    intro he
    refine ⟨_,(hm.2 _ (numMem M i)).2,?_⟩
    change M.app s (num M i) = M.app s (num M j) at he
    rw [he]
    exact (hm.2 _ (numMem M j)).2
  | mem i j =>
    obtain ⟨v,hv⟩ := separate b (P := fun s =>
      ∃ x y, M.atPair s (num M i) x ∧ M.atPair s (num M j) y ∧ M.mem x y) (by fo)
    refine ⟨v,derivesAtom (.inr ⟨_,_,numMem M i,numMem M j,.inr ⟨isNode ..,hv⟩⟩),
      fun s => (hv s).trans (and_congr_right fun hs => ?_)⟩
    have hm := (hb _).mp hs
    constructor
    · rintro ⟨x,y,h,k,e⟩
      rw [(val (graph hm) h).2,(val (graph hm) k).2] at e
      exact e
    exact fun e => ⟨_,_,(hm.2 _ (numMem M i)).2,(hm.2 _ (numMem M j)).2,e⟩
  | imp φ ψ ih jh =>
    obtain ⟨p,hp,k⟩ := ih
    obtain ⟨q,hq,l⟩ := jh
    obtain ⟨v,hv⟩ := separate b (P := fun s => M.mem s p → M.mem s q) (by fo)
    refine ⟨v,derivesImpl hp hq ⟨isNode ..,hv⟩,fun s => (hv s).trans
      (and_congr_right fun hs => ?_)⟩
    rw [k s,l s,and_iff_right hs,and_iff_right hs]
    rfl
  | all φ ih =>
    obtain ⟨p,hp,k⟩ := ih
    obtain ⟨v,hv⟩ := separate b (P := fun s =>
      ∀ x, M.mem x a → ∀ t, M.mem t b → Pushes M x s t → M.mem t p)
      (by repeat' stackStep)
    refine ⟨v,derivesAll hp ⟨isNode ..,hv⟩,fun s => (hv s).trans
      (and_congr_right fun hs => ?_)⟩
    have hm := (hb s).mp hs
    constructor
    · intro h x hx
      obtain ⟨t,ht,he⟩ := prepend hm hx
      have h' := ((k _).mp (h x hx _ ((hb _).mpr ht) he)).2
      rw [pushView ht he hm] at h'
      exact h'
    intro h x hx t ht he
    apply (k _).mpr
    rw [pushView ((hb _).mp ht) he hm]
    exact ⟨ht,h x hx⟩

def Slice (M : Sets.{u}) (a b s v w : M.obj) :=
  ∀ x, M.mem x w ↔ M.mem x a ∧ ∃ t, M.mem t b ∧ Pushes M x s t ∧ M.mem t v

def Defined (M : Sets.{u}) (a w : M.obj) :=
  w = M.empty ∨ ∃ b p v s, Stacks M a b ∧ Derives M a b p v ∧ M.mem s b ∧ Slice M a b s v w

def DefStage (M : Sets.{u}) (a d : M.obj) := ∀ w, M.mem w d ↔ Defined M a w

theorem D.defined {a w : α → M.obj} (ha : E.V a) (hw : E.V w) :
    D E (fun x => Defined M (a x) (w x)) := by
  unfold Defined Slice
  repeat' first | apply D.derives | stackStep

theorem D.defStage {a d : α → M.obj} (ha : E.V a) (hd : E.V d) :
    D E (fun x => DefStage M (a x) (d x)) := by
  unfold DefStage
  repeat' first | apply D.defined | foStep

theorem defExists (a : M.obj) : ∃ d, DefStage M a d := by
  obtain ⟨d,hd⟩ := separate (M.power a) (P := Defined M a) (D.defined ((Context.base M).constant _) root)
  refine ⟨d,fun x => (hd x).trans (and_iff_right_of_imp ?_)⟩
  intro h
  apply (z.power_spec ..).mpr
  rcases h with rfl|⟨_,_,_,_,_,_,_,he⟩
  · exact fun _ hx => (z.empty_spec _ hx).elim
  exact fun _ hx => ((he _).mp hx).1

theorem definedBy {s : Nat → M.obj} (φ : Formula) (hs : ∀ i, M.mem (s i) a)
    (hw : ∀ x, M.mem x w ↔ M.mem x a ∧ Holds M (fun t => M.mem t a) (push x s) φ) :
    Defined M a w := by
  obtain ⟨b,hb⟩ := powerMaps M.omega a
  obtain ⟨v,hv,k⟩ := satisfies hb φ
  obtain ⟨u,hu,h⟩ := approximate hs (width φ)
  refine .inr ⟨b,code M φ,v,u,hb,hv,(hb _).mpr hu,fun x => (hw x).trans
    (and_congr_right fun hx => ?_)⟩
  have he := finiteSupport (M := M) (A := fun t => M.mem t a) (s := push x s)
    (t := push x (stackView M u)) φ (by
      rintro (_|i) hi
      · rfl
      exact (h i (by omega)).symm)
  constructor
  · intro e
    obtain ⟨t,ht,h'⟩ := prepend hu hx
    refine ⟨t,(hb _).mpr ht,h',(k _).mpr ⟨(hb _).mpr ht,?_⟩⟩
    rw [pushView ht h' hu]
    exact he.mp e
  rintro ⟨t,ht,h',hm⟩
  have hh := ((k _).mp hm).2
  rw [pushView ((hb _).mp ht) h' hu] at hh
  exact he.mpr hh

end IU611.L
