import IU4103SmallTargets
set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace IU4103
open IU4102 Form
universe u
variable {V : Type u} [Membership V V]

def capEntry (θ a p : V) := ∃ T c, sub T θ ∧ le c a ∧ pair p T c
def capList (w θ a C : V) :=
  (∀ p, p ∈ C → capEntry θ a p) ∧ ∃ n L, n ∈ w ∧ fam L (el n) ∧
    ∀ p, p ∈ C ↔ ∃ i, val L i p
def indexed (f n : V) := fam f (el n)

def capEntryF (θ a p : Nat) : F :=
  (ex (ex (both (subF 1 (θ+2)) (both (alt (.mem 0 (a+2)) (.eq 0 (a+2))) (pairF (p+2) 1 0)))))

theorem capEntryS (s : Nat → V) (θ a p : Nat) :
    sat (capEntryF θ a p) s ↔ capEntry (s θ) (s a) (s p) := by
  simp only [capEntryF,capEntry,le,exS,andS,subS,orS,sat,pairS,push]

def indexedF (f n : Nat) : F :=
  (both (.all (.imp (.mem 0 (f+1)) (ex (ex (both (.mem 1 (n+3)) (both (.eq 0 0) (pairF 2 1 0))))))) (.all (.imp (.mem 0 (n+1)) (ex (.all (iffF (valF (f+3) 2 0) (.eq 0 1)))))))

theorem indexedS (s : Nat → V) (f n : Nat) :
    sat (indexedF f n) s ↔ indexed (s f) (s n) := by
  simp only [indexedF,indexed,fam,graph,el,eq_self,true_and,andS,sat,exS,pairS,iffS,valS,push]

def capListF (w θ a C : Nat) : F :=
  (both (.all (.imp (.mem 0 (C+1)) (capEntryF (θ+1) (a+1) 0))) (ex (ex (both (.mem 1 (w+2)) (both (indexedF 0 1) (.all (iffF (.mem 0 (C+3)) (ex (valF 2 0 1)))))))))

theorem capListS (s : Nat → V) (w θ a C : Nat) :
    sat (capListF w θ a C) s ↔ capList (s w) (s θ) (s a) (s C) := by
  simp only [capListF,capList,indexed,andS,sat,capEntryS,exS,indexedS,iffS,valS,push]


theorem capUniverse (H : ZF V) (w θ a : V) : internal (capList w θ a) := by
  obtain ⟨s,hs⟩ := H.2.2.2.2.2.1 θ
  obtain ⟨b,hb⟩ := adjunction H a a
  obtain ⟨d,hd⟩ := pairBound H s b
  obtain ⟨z,hz⟩ := H.2.2.2.2.2.1 d
  obtain ⟨X,e⟩ := sep H z (capList w θ a)
    (capListF 1 2 3 0) (push w (push θ (fun _ => a)))
    (by intro; simp only [capListS,push])
  refine ⟨X,fun C => (e C).trans (and_iff_right_of_imp ?_)⟩
  intro h
  apply (hz C).mpr
  intro p hp
  obtain ⟨T,c,st,l,k⟩ := h.1 p hp
  exact hd T c p ((hs T).mpr st) ((hb c).mpr l) k

theorem emptyCaps {w θ a z : V} (hz : void z) (zw : z ∈ w) :
    capList w θ a z := by
  have h : fam z (el z) :=
    ⟨fun p hp => (hz p hp).elim,fun i hi => (hz i hi).elim⟩
  exact ⟨fun p hp => (hz p hp).elim,z,z,zw,h,fun p =>
    ⟨fun hp => (hz p hp).elim,fun ⟨i,hi⟩ => (hz i (typed h hi).1).elim⟩⟩

theorem nextCaps (H : ZF V) {w θ a C U c : V} (hw : omega w)
    (hC : capList w θ a C) (hU : sub U θ) (hc : le c a) :
    ∃ D, capList w θ a D ∧ ∀ T d, val D T d ↔ val C T d ∨ (T = U ∧ d = c) := by
  obtain ⟨h, n,L, nw,g,r⟩ := hC
  obtain ⟨m,mw,s⟩ := hw.1.2 n nw
  obtain ⟨p,hp⟩ := pairExists H U c
  obtain ⟨D,k⟩ := adjunction H C p
  obtain ⟨q,hq⟩ := pairExists H n p
  obtain ⟨M,l⟩ := adjunction H L q
  have app (i y : V) : val M i y ↔ val L i y ∨ (i = n ∧ y = p) := by
    constructor
    · rintro ⟨b,hb,t⟩
      rcases (l b).mp hb with e|e
      · exact .inl ⟨b,e,t⟩
      · subst b; exact .inr (pairInj t hq)
    · rintro (⟨b,hb,t⟩|⟨rfl,rfl⟩)
      · exact ⟨b,(l b).mpr (.inl hb),t⟩
      · exact ⟨q,(l q).mpr (.inr rfl),hq⟩
  refine ⟨D,⟨?_,m,M,mw,⟨?_,?_⟩,?_⟩,?_⟩
  · intro b hb
    rcases (k b).mp hb with e|e
    · exact h b e
    · subst b; exact ⟨U,c,hU,hc,hp⟩
  · intro b hb
    rcases (l b).mp hb with e|e
    · obtain ⟨i,y,hi,_,t⟩ := g.1 b e
      exact ⟨i,y,(s i).mpr (.inl hi),trivial,t⟩
    · subst b; exact ⟨n,p,(s n).mpr (.inr rfl),trivial,hq⟩
  · intro i hi
    rcases (s i).mp hi with e|e
    · obtain ⟨y,iy⟩ := g.2 i e
      refine ⟨y,fun z => (app i z).trans ⟨?_,fun eq => .inl ((iy z).mpr eq)⟩⟩
      rintro (v|⟨rfl,_⟩)
      · exact (iy z).mp v
      · exact (asymm H e e).elim
    · subst i
      refine ⟨p,fun z => (app n z).trans ⟨?_,fun t => .inr ⟨rfl,t⟩⟩⟩
      rintro (v|⟨_,t⟩)
      · have nn : n ∈ n := (typed g v).1
        exact (asymm H nn nn).elim
      · exact t
  · intro z
    refine (k z).trans ⟨?_,?_⟩
    · rintro (v|e)
      · obtain ⟨i,u⟩ := (r z).mp v
        exact ⟨i,(app i z).mpr (.inl u)⟩
      · exact ⟨n,(app n z).mpr (.inr ⟨rfl,e⟩)⟩
    · rintro ⟨i,u⟩
      exact ((app i z).mp u).elim (fun v => .inl ((r z).mpr ⟨i,v⟩)) (fun v => .inr v.2)
  · intro T d
    constructor
    · rintro ⟨b,hb,t⟩
      rcases (k b).mp hb with e|e
      · exact .inl ⟨b,e,t⟩
      · subst b; exact .inr (pairInj t hp)
    · rintro (⟨b,hb,t⟩|⟨rfl,rfl⟩)
      · exact ⟨b,(k b).mpr (.inl hb),t⟩
      · exact ⟨p,(k p).mpr (.inr rfl),hp⟩
end IU4103
