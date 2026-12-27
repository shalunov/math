import IU611Ranges

/-! The obstruction for power sets of ordinals, in arbitrary membership
models, using only ZF and determinacy for internal natural-move games. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

open IU16410
namespace IU611
universe u
variable {M : Sets.{u}} [z : ZF M]

local infixl:80 " ◃ " => get M
open F T
variable {B f x y : M.obj}

def Lex (M : Sets.{u}) (d a b : M.obj) :=
  ∃ i, M.mem i d ∧ M.mem i a ∧ ¬ M.mem i b ∧ ∀ j, M.mem j i → (M.mem j a ↔ M.mem j b)

variable {a b c d q w : M.obj}

omit z in
theorem asymmetric (hd : M.Ordinal d) (h : Lex M d a b) : ¬ Lex M d b a := by
  obtain ⟨i,hi,h₁,h₂,h₃⟩ := h
  rintro ⟨j,hj,k₁,k₂,k₃⟩
  rcases hd.2.2 _ _ hi hj with rfl | ij | ji
  · exact h₂ k₁
  · exact h₂ ((k₃ _ ij).mpr h₁)
  exact k₂ ((h₃ _ ji).mpr k₁)

theorem compareLex (hd : M.Ordinal d) (ha : M.sub a d) (hb : M.sub b d) (ne : a ≠ b) :
    Lex M d a b ∨ Lex M d b a := by
  have dp : DefPred M (fun i => ¬ (M.mem i a ↔ M.mem i b)) :=
    ⟨neg (iffP (.mem 0 1) (.mem 0 2)),push a (env b),fun i => by simp [push,env]⟩
  have h : ∃ i, M.mem i d ∧ ¬ (M.mem i a ↔ M.mem i b) := by
    apply Classical.byContradiction
    intro h'
    apply ne
    apply z.ext
    intro i
    by_cases hi : M.mem i d
    · exact Classical.byContradiction (fun k => h' ⟨i,hi,k⟩)
    exact iff_of_false (fun k => hi (ha i k)) (fun k => hi (hb i k))
  obtain ⟨i,hi,h'⟩ := h
  obtain ⟨j,hj,k,hm⟩ := minimal dp hi h'
  have eq (l) (hl : M.mem l j) : M.mem l a ↔ M.mem l b :=
    Classical.byContradiction (hm _ (hd.1 _ hj _ hl) hl)
  by_cases hja : M.mem j a
  · exact Or.inl ⟨j,hj,hja,fun h' => k (iff_of_true hja h'),eq⟩
  have hjb : M.mem j b := Classical.byContradiction (fun h' => k (iff_of_false hja h'))
  exact Or.inr ⟨j,hj,hjb,hja,fun l hl => (eq l hl).symm⟩

def Test (M : Sets.{u}) (c d f x y : M.obj) : Prop :=
  ∃ a b, M.mem a c ∧ M.mem b c ∧ Codes M x a ∧ Codes M y b ∧
     Lex M d (get M f a) (get M f b)

theorem testDef (c d f : M.obj) : DefRel M (Test M c d f) := by
  let lex := ex (conj (.mem 0 9) (conj (T.mem 0 (.app 10 2)) (conj
    (neg (T.mem 0 (.app 10 1))) (.all (.imp (.mem 0 1)
      (iffP (T.mem 0 (.app 11 3)) (T.mem 0 (.app 11 2))))))))
  let p := ex (ex (conj (.mem 1 4) (conj (.mem 0 4) (conj (codesF 3 1 5 6 7)
    (conj (codesF 2 0 5 6 7) lex)))))
  refine ⟨p,push c (push M.omega (push M.one (push M.empty (push d (env f))))),
    fun x y => ?_⟩
  simp [p,lex,codesF,hitF,eval,push,env,Test,Lex,Codes,Hit]

theorem readTest (hc : Cantor M c)
    (ker : ∀ i j, M.mem i c → M.mem j c → (f ◃ i = f ◃ j ↔ E0 M i j))
    (hx : Baire M x) (hy : Baire M y)
    (ha : M.mem a c) (hb : M.mem b c) (ca : Codes M x a) (cb : Codes M y b) :
    Test M c d f x y ↔ Lex M d (f ◃ a) (f ◃ b) := by
  constructor
  · rintro ⟨i,j,hi,hj,ci,cj,h⟩
    have e := (ker i a hi ha).mpr (rangeAgreement ci ca ((hc _).mp hi)
      ((hc _).mp ha) (fun _ _ _ _ => Iff.rfl) hx hx)
    have k := (ker j b hj hb).mpr (rangeAgreement cj cb ((hc _).mp hj)
      ((hc _).mp hb) (fun _ _ _ _ => Iff.rfl) hy hy)
    rw [e,k] at h
    exact h
  exact fun h => ⟨a,b,ha,hb,ca,cb,h⟩

/-- A tail-invariant map into a power set of an ordinal identifies
two different eventual-equality classes. The only AD hypothesis is
determinacy on internally coded payoffs, strategies and streams. -/
theorem noInjectionPower (ad : AD M) (hc : Cantor M c) (hq : Quotient M c q)
    (hd : M.Ordinal d) : ¬ M.AtMost q (M.power d) := by
  intro h
  obtain ⟨g,hg,ker⟩ := (injectionIff hc hq).mp h
  have k (i j) (hi : M.mem i c) (hj : M.mem j c) : g ◃ i = g ◃ j ↔ E0 M i j := by
    rw [getMap hg hi,getMap hg hj,ker _ _ hi hj]
  obtain ⟨x,y,v,u,hx,hy,hv,hu,l,et,es,he⟩ := race ad (testDef c d g)
  obtain ⟨a,ha,ca⟩ := rangeCode hc x
  obtain ⟨b,hb,cb⟩ := rangeCode hc y
  obtain ⟨r,hr,cr⟩ := rangeCode hc v
  obtain ⟨s,hs,cs⟩ := rangeCode hc u
  have exs : g ◃ a = g ◃ s := by
    apply (k _ _ ha hs).mpr
    apply rangeAgreement ca cs ((hc _).mp ha) ((hc _).mp hs) _ hx hu
    intro n _ ne _
    rw [tailHit ne]
    apply exists_congr
    intro i
    apply and_congr_right
    intro hi
    rw [et i hi]
  have eyr : g ◃ b = g ◃ r := by
    apply (k _ _ hb hr).mpr
    apply rangeAgreement cb cr ((hc _).mp hb) ((hc _).mp hr) _ hy hv
    intro n _ ne ne'
    rw [tailHit ne,tailHit ne']
    apply exists_congr
    intro i
    apply and_congr_right
    intro hi
    rw [es i hi]
  rw [readTest hc k hx hy ha hb ca cb,readTest hc k hv hu hr hs cr cs,← exs,← eyr] at he
  have ne : g ◃ a ≠ g ◃ b := fun e =>
    rangeApart hx l ca cb ((hc _).mp ha) ((hc _).mp hb) ((k a b ha hb).mp e)
  rcases compareLex hd ((z.power_spec ..).mp (getVal hg ha))
    ((z.power_spec ..).mp (getVal hg hb)) ne with left|right
  · exact asymmetric hd left (he.mp left)
  exact asymmetric hd right (he.mpr right)

theorem omegaOneOrdinal (M : Sets.{u}) [Z : ZF M] : M.Ordinal M.omegaOne := by
  have ord (x) (h : M.mem x M.omegaOne) := ((Z.omegaOne_spec _).mp h).1
  refine ⟨?_,fun x hx => (ord x hx).1,fun x y hx hy => ordinalCompare (ord x hx) (ord y hy)⟩
  intro x hx y hy
  obtain ⟨h,k⟩ := (Z.omegaOne_spec _).mp hx
  refine (Z.omegaOne_spec _).mpr ⟨⟨h.2.1 _ hy,?_,?_⟩,atMostTrans (subsetInj (h.1 _ hy)) k⟩
  · exact fun i hi => h.2.1 _ (h.1 _ hy _ hi)
  exact fun i j hi hj => h.2.2 _ _ (h.1 _ hy _ hi) (h.1 _ hy _ hj)

theorem noInjectionW (ad : AD M) (hc : Cantor M c) (hq : Quotient M c q)
    (hw : IsW M w) : ¬ M.AtMost q w := by
  have sub : M.sub w (M.power M.omegaOne) := fun a ha =>
    (z.power_spec ..).mpr (((hw _).mp ha).1)
  exact fun h => noInjectionPower ad hc hq (omegaOneOrdinal M) (atMostTrans h (subsetInj sub))

theorem qhc_three_to_one {s : M.obj} (ad : AD M) (hc : Cantor M c) (hq : Quotient M c q)
    (hw : IsW M w) (h : M.AtMost s w) : ¬ M.AtMost q s :=
  fun h' => noInjectionW ad hc hq hw (atMostTrans h' h)

end IU611
