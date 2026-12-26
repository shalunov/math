import IU4103Formulas
import IU4103Upper
set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace IU4103
open IU4102 Form
universe u
variable {V : Type u} [Membership V V]

def obeysCaps (C j : V) := ∀ T c : V, val C T c → boundedOn j T c
def competing (Q a θ R C t j : V) := adm Q a θ R j ∧ boundedOn j θ t ∧ obeysCaps C j
def exceptional (Q a R T : V) :=
  ∃ p S Z, p ∈ R ∧ rule p S T Z ∧ ¬ ∃ d,
    le d a ∧ allows Q d Z ∧ ∀ e, le e a → allows Q e Z → le e d
def countablyManyNoMaxTargets (w Q a R : V) := emb (exceptional Q a R) (el w)
def wellOrderable (R : V) := ∃ β, ord β ∧ emb (el R) (el β)

def obeysCapsF (C j : Nat) : F :=
  (.all (.all (.imp (valF (C+2) 1 0) (boundedOnF (j+2) 1 0))))

theorem obeysCapsS (s : Nat → V) (C j : Nat) :
    sat (obeysCapsF C j) s ↔ obeysCaps (s C) (s j) := by
  simp only [obeysCapsF,obeysCaps,sat,valS,boundedOnS,push]

def competingF (Q a θ R C t j : Nat) : F :=
  (both (admF Q a θ R j) (both (boundedOnF j θ t) (obeysCapsF C j)))

theorem competingS (s : Nat → V) (Q a θ R C t j : Nat) :
    sat (competingF Q a θ R C t j) s ↔ competing (s Q) (s a) (s θ) (s R) (s C) (s t) (s j) := by
  simp only [competingF,competing,andS,admS,boundedOnS,obeysCapsS]

def exceptionalF (Q a R T : Nat) : F :=
  (ex (ex (ex (both (.mem 2 (R+3)) (both (ruleF 2 1 (T+3) 0) (.imp (ex (both (alt (.mem 0 (a+4)) (.eq 0 (a+4))) (both (allowsF (Q+4) 0 1) (.all (.imp (alt (.mem 0 (a+5)) (.eq 0 (a+5))) (.imp (allowsF (Q+5) 0 2) (alt (.mem 0 1) (.eq 0 1)))))))) (.bot)))))))

theorem exceptionalS (s : Nat → V) (Q a R T : Nat) :
    sat (exceptionalF Q a R T) s ↔ exceptional (s Q) (s a) (s R) (s T) := by
  simp only [exceptionalF,exceptional,le,Not,exS,andS,sat,ruleS,orS,allowsS,push]


theorem adjunction (H : ZF V) (a x : V) : ∃ b : V, ∀ z : V, z ∈ b ↔ z ∈ a ∨ z = x := by
  obtain ⟨s,hs⟩ := H.2.2.2.1 x x
  obtain ⟨p,hp⟩ := H.2.2.2.1 a s
  obtain ⟨b,hb⟩ := H.2.2.2.2.1 p
  refine ⟨b,fun z => (hb z).trans ⟨?_,?_⟩⟩
  · rintro ⟨u,hu,k⟩
    rcases (hp u).mp hu with h|h
    · exact .inl (h ▸ k)
    · exact .inr (((hs z).mp (h ▸ k)).elim id id)
  · rintro (k|k)
    · exact ⟨a,(hp a).mpr (.inl rfl),k⟩
    · exact ⟨s,(hp s).mpr (.inr rfl),(hs z).mpr (.inl k)⟩

theorem pairBound (H : ZF V) (a b : V) :
    ∃ D : V, ∀ x y p : V, x ∈ a → y ∈ b → pair p x y → p ∈ D := by
  obtain ⟨t,ht⟩ := H.2.2.2.1 a b
  obtain ⟨s,hs⟩ := H.2.2.2.2.1 t
  obtain ⟨q,hq⟩ := H.2.2.2.2.2.1 s
  obtain ⟨D,hD⟩ := H.2.2.2.2.2.1 q
  refine ⟨D,?_⟩
  rintro x y p hx hy ⟨u,v,hu,hv,hp⟩
  have xs := (hs x).mpr ⟨a,(ht a).mpr (.inl rfl),hx⟩
  have ys := (hs y).mpr ⟨b,(ht b).mpr (.inr rfl),hy⟩
  apply (hD p).mpr
  intro z hz
  apply (hq z).mpr
  intro w hw
  rcases (hp z).mp hz with e|e
  · subst z
    rcases (hu w).mp hw with k|k <;> exact k.symm ▸ xs
  · subst z
    rcases (hv w).mp hw with k|k
    · exact k.symm ▸ xs
    · exact k.symm ▸ ys

/-- A set in V of all the original admissible vectors through t under
the specified caps. This works with any internal set of caps. -/
theorem competingSet (H : ZF V) (Q a θ R C t : V) :
    internal (competing Q a θ R C t) := by
  obtain ⟨b,hb⟩ := adjunction H a a
  obtain ⟨p,hp⟩ := pairBound H θ b
  obtain ⟨D,hD⟩ := H.2.2.2.2.2.1 p
  obtain ⟨J,hJ⟩ := sep H D (competing Q a θ R C t) (competingF 1 2 3 4 5 6 0)
    (push Q (push a (push θ (push R (push C (fun _ => t))))))
    (by intro; simp only [competingS,push])
  refine ⟨J,fun j => (hJ j).trans (and_iff_right_of_imp ?_)⟩
  intro k
  apply (hD j).mpr
  intro z hz
  obtain ⟨i,y,hi,hy,pz⟩ := k.1.1.1 z hz
  exact hp i y z hi ((hb y).mpr hy) pz

theorem capExtension (H : ZF V) (Q a θ R C t U c : V) :
    ∃ D, ∀ j, competing Q a θ R D t j ↔
      competing Q a θ R C t j ∧ boundedOn j U c := by
  obtain ⟨p,hp⟩ := pairExists H U c
  obtain ⟨D,hD⟩ := adjunction H C p
  refine ⟨D,fun j => ⟨?_,?_⟩⟩
  · rintro ⟨adm',k,g⟩
    refine ⟨⟨adm',k,?_⟩,g U c ⟨p,(hD p).mpr (.inr rfl),hp⟩⟩
    rintro T d ⟨q,hq,l⟩
    exact g T d ⟨q,(hD q).mpr (.inl hq),l⟩
  · rintro ⟨⟨adm',k,g⟩,l⟩
    refine ⟨adm',k,?_⟩
    rintro T d ⟨q,hq,m⟩
    rcases (hD q).mp hq with h|h
    · exact g T d ⟨q,h,m⟩
    · subst q
      obtain ⟨rfl,rfl⟩ := pairInj m hp
      exact l

theorem exceptionalSet (H : ZF V) {θ R : V} (hr : rules R θ) (Q a : V) :
    internal (exceptional Q a R) := by
  obtain ⟨D,hD⟩ := H.2.2.2.2.2.1 θ
  obtain ⟨B,hB⟩ := sep H D (exceptional Q a R)
    (exceptionalF 1 2 3 0) (push Q (push a (fun _ => R)))
    (by intro; simp only [exceptionalS,push])
  refine ⟨B,fun T => (hB T).trans (and_iff_right_of_imp ?_)⟩
  rintro ⟨_,_,_,p,r,_⟩
  exact (hD T).mpr (ruleData hr p r).2.1

/-- The fixed enumeration is chosen once for all internal capped systems.
Each running union is t-small and eventually covers each small exceptional T. -/
theorem finiteRunningUnions (H : ZF V) {Q a θ R w : V} (hw : omega w)
    (hr : rules R θ) (hc : countablyManyNoMaxTargets w Q a R) :
    ∃ f, graph f (exceptional Q a R) (el w) ∧
      (∀ x y z, val f x z → val f y z → x = y) ∧
      ∀ C t, ord t → ¬ void t → ∃ J B,
        (∀ j, j ∈ J ↔ competing Q a θ R C t j) ∧ fam B (el w) ∧
        (∀ n U, val B n U ↔ n ∈ w ∧ running J t f θ n U) ∧
        (∀ n U, val B n U → sub U θ ∧ small J t U) ∧
        (∀ n m U W, val B n U → val B m W → sub n m → sub U W) ∧
        ∀ T, exceptional Q a R T → small J t T →
          ∃ n, n ∈ w ∧ ∀ m U, sub n m → val B m U → sub T U := by
  obtain ⟨f,g,inj⟩ := hc
  refine ⟨f,g,inj,?_⟩
  intro C t ht h0
  obtain ⟨J,hJ⟩ := competingSet H Q a θ R C t
  obtain ⟨B,hB,q⟩ := runningSequence H J t f θ w
  refine ⟨J,B,hJ,hB,q,?_,?_,?_⟩
  · intro n U h
    exact ⟨fun x hx => ((((q n U).mp h).2 x).mp hx).1,runningSmall H ht h0 hw inj hB q n U h⟩
  · intro n m U W k l
    exact runningMono ((q n U).mp k).2 ((q m W).mp l).2
  · intro T e u
    obtain ⟨i,v⟩ := total g e
    obtain ⟨n,hn,s⟩ := hw.1.2 i (typed g v).2
    obtain ⟨_,_,_,p,r,_⟩ := e
    refine ⟨n,hn,?_⟩
    intro m U l k x hx
    exact (((q m U).mp k).2 x).mpr ⟨(ruleData hr p r).2.1 _ hx,T,i,v,
      l _ ((s i).mpr (.inr rfl)),u,hx⟩
end IU4103
