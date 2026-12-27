import IU611OrdPairing

/-! Ordinal-labelled finite terms with one binary operation, adjunction.
Both code and proof table belong to the model. Internal induction also
covers models with nonstandard natural numbers. -/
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

def Add (M : Sets.{u}) (x y t : M.obj) :=
  ∀ w, M.mem w t ↔ M.mem w y ∨ w = x

def TermStep (M : Sets.{u}) (s i x : M.obj) :=
  (M.Ordinal x ∧ Encode M M.empty x i) ∨
  ∃ j k l y t, Encode M M.one l i ∧ Encode M j k l ∧
    M.atPair s j y ∧ M.atPair s k t ∧ Add M y t x

def Stable (M : Sets.{u}) (t s : M.obj) :=
  ∀ i x, M.atPair t i x → TermStep M s i x → M.atPair s i x

def Interpret (M : Sets.{u}) (i x : M.obj) :=
  ∃ t, M.atPair t i x ∧ ∀ s, M.sub s t → Stable M t s → M.atPair s i x

def Expressible (M : Sets.{u}) (x : M.obj) :=
  ∃ i, M.Ordinal i ∧ Interpret M i x

theorem D.termStep {s i x : α → M.obj} (hs : E.V s) (hi : E.V i) (hx : E.V x) :
    D E (fun t => TermStep M (s t) (i t) (x t)) := by
  unfold TermStep Add
  repeat' first | apply D.encode | foStep

theorem D.interpret {i x : α → M.obj} (hi : E.V i) (hx : E.V x) :
    D E (fun t => Interpret M (i t) (x t)) := by
  unfold Interpret Stable
  repeat' first | apply D.termStep | foStep

theorem D.expressible {x : α → M.obj} (hx : E.V x) :
    D E (fun t => Expressible M (x t)) := by
  unfold Expressible
  repeat' first | apply D.interpret | foStep

omit z in
theorem TermStep.mono (h : TermStep M s i x) (k : M.sub s t) : TermStep M t i x := by
  rcases h with h|⟨j,l,m,y,v,e,f,g,p,r⟩
  · exact .inl h
  exact .inr ⟨_,_,_,_,_,e,f,k _ g,k _ p,r⟩

theorem Stable.includes (h : Stable M t s) (sub : M.sub d t)
    (k : ∀ w, M.sub w d → Stable M d w → M.atPair w i x) : M.atPair s i x := by
  obtain ⟨w,e⟩ := separate d (P:=fun v => M.mem v s) (by fo)
  have sub₁ : M.sub w d := fun _ u => ((e _).mp u).1
  have sub₂ : M.sub w s := fun _ u => ((e _).mp u).2
  have c : Stable M d w := fun _ _ p q => (e _).mpr ⟨p,h _ _ (sub _ p) (q.mono sub₂)⟩
  exact sub₂ _ (k w sub₁ c)

theorem interpretLeaf (hx : M.Ordinal x) (e : Encode M M.empty x i) :
    Interpret M i x := by
  have k : M.atPair (M.singleton (M.ordered i x)) i x := single.mpr rfl
  exact ⟨_,k,fun _ _ h => h _ _ k (.inl ⟨hx,e⟩)⟩

theorem interpretAdd (e : Encode M M.one l i) (f : Encode M j k l)
    (u : Interpret M j y) (v : Interpret M k t) (a : Add M y t x) :
    Interpret M i x := by
  obtain ⟨b,_,hb⟩ := u
  obtain ⟨c,_,hc⟩ := v
  let d := adjoin M (M.ordered i x) (join M b c)
  have g : M.atPair d i x := adjoinH.mpr (.inr rfl)
  refine ⟨_,g,fun w _ h => h _ _ g (.inr ⟨_,_,_,_,_,e,f,?_,?_,a⟩)⟩
  · exact h.includes (fun _ k => adjoinH.mpr (.inl (joinH.mpr (.inl k)))) hb
  exact h.includes (fun _ k => adjoinH.mpr (.inl (joinH.mpr (.inr k)))) hc

theorem interpretStep (h : TermStep M s i x)
    (u : ∀ j y, M.atPair s j y → Interpret M j y) : Interpret M i x := by
  rcases h with ⟨o,e⟩|⟨j,k,l,y,t,e,f,g,q,a⟩
  · exact interpretLeaf o e
  exact interpretAdd e f (u _ _ g) (u _ _ q) a

theorem Interpret.invert (h : Interpret M i x) :
    ∃ s, TermStep M s i x ∧ ∀ j y, M.atPair s j y → Interpret M j y := by
  obtain ⟨t,_,cl⟩ := h
  obtain ⟨s,_,hs⟩ := filterTable t (P:=Interpret M)
    (by apply D.binary;apply D.interpret <;> fo)
  have k (j y) (l : M.atPair s j y) := ((hs _ _).mp l).2
  obtain ⟨w,sub,hw⟩ := filterTable t (P:=TermStep M s)
    (by apply D.binary;apply D.termStep <;> fo)
  have inc (j y) (l : M.atPair w j y) : M.atPair s j y :=
    (hs _ _).mpr (And.imp_right (fun e => interpretStep e k) ((hw j y).mp l))
  have c : Stable M t w := by
    intro j y p q
    apply (hw _ _).mpr
    refine ⟨p,?_⟩
    rcases q with q|⟨_,_,_,_,_,e,f,g,v,a⟩
    · exact .inl q
    exact .inr ⟨_,_,_,_,_,e,f,inc _ _ g,inc _ _ v,a⟩
  exact ⟨_,((hw _ _).mp (cl _ sub c)).2,k⟩

theorem Interpret.unique (h : Interpret M i x) (v : Interpret M i y) : x = y := by
  let P := fun i x => ∀ y, Interpret M i y → x = y
  obtain ⟨t,_,cl⟩ := h
  obtain ⟨s,sub,hs⟩ := filterTable t (P:=P)
    (by apply D.binary;unfold P;repeat' first | apply D.interpret | foStep)
  have c : Stable M t s := by
    intro j a p q
    refine (hs _ _).mpr ⟨p,fun b u => ?_⟩
    obtain ⟨w,k,ih⟩ := u.invert
    rcases q with ⟨_,e⟩|⟨_,_,_,_,_,e,f,g,l,r⟩ <;>
      rcases k with ⟨_,e'⟩|⟨_,_,_,_,_,e',f',g',l',r'⟩
    · exact (e.inj e').2
    · exact (nonzero _ (e'.inj e).1).elim
    · exact (nonzero _ (e.inj e').1).elim
    obtain ⟨_,rfl⟩ := e.inj e'
    obtain ⟨rfl,rfl⟩ := f.inj f'
    obtain rfl := ((hs _ _).mp g).2 _ (ih _ _ g')
    obtain rfl := ((hs _ _).mp l).2 _ (ih _ _ l')
    exact z.ext _ _ (fun w => (r w).trans (r' w).symm)
  exact ((hs _ _).mp (cl _ sub c)).2 _ v

theorem expressOrd (h : M.Ordinal x) : Expressible M x := by
  obtain ⟨_,o,e⟩ := encodeExists (emptyOrdinal M) h
  exact ⟨_,o,interpretLeaf h e⟩

theorem Expressible.add (h : Expressible M x) (g : Expressible M y) (a : Add M x y t) :
    Expressible M t := by
  obtain ⟨_,o,u⟩ := h
  obtain ⟨_,p,v⟩ := g
  obtain ⟨_,q,f⟩ := encodeExists o p
  obtain ⟨_,m,e⟩ := encodeExists (succOrdinal (emptyOrdinal M)) q
  exact ⟨_,m,interpretAdd e f u v a⟩

end IU611.L
