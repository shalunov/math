import IU13B1Chain
import IU13B1RegularSmall

/-! Decision alternatives for an arbitrary name. At a coordinate the
interpreted relation can be missing, have two different values, or give
one stable value. All three alternatives are decided on a dense set. -/
namespace IU13B1.Dom
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU13B1.Large IU13B1.Reflection
universe u
variable {M : ZFCModel.{u}} {δ P L D i q r y : M.obj}

def offers (M : ZFCModel.{u}) (δ P L D i q y : M.obj) :=
  M.mem y δ ∧ witness M P L D i q y

def decision (M : ZFCModel.{u}) (δ P L D i q y : M.obj) :=
  (∀ r z, M.mem r P → M.atPair L r q → ¬ offers M δ P L D i r z) ∨
  (∃ z t, offers M δ P L D i q z ∧ offers M δ P L D i q t ∧ ¬z = t) ∨
  (offers M δ P L D i q y ∧
    ∀ r z, M.mem r P → M.atPair L r q → offers M δ P L D i r z → z = y)

theorem offers_def (M : ZFCModel.{u}) (δ P L D i q y : Nat) :
    M.D (fun s => offers M (s δ) (s P) (s L) (s D) (s i) (s q) (s y)) := by
  unfold offers witness
  int16410

theorem decision_def (M : ZFCModel.{u}) (δ P L dn i q y : Nat) :
    M.D (fun s => decision M (s δ) (s P) (s L) (s dn) (s i) (s q) (s y)) := by
  unfold decision
  repeat first | apply offers_def | apply D.every | apply D.some | apply D.atom |
    apply D.atPair | apply D.equal | apply D.either | apply D.both | apply D.neg | apply D.imp

theorem offers_stronger (o : OrderOn M P L)
    (hq : M.mem q P) (hr : M.mem r P) (l : M.atPair L r q)
    (h : offers M δ P L D i q y) : offers M δ P L D i r y := by
  obtain ⟨hy,p,v,hp,t,e,s⟩ := h
  exact ⟨hy,p,v,hp,o.transitive _ _ _ hr hq hp l t,e,s⟩

theorem decision_stronger (o : OrderOn M P L)
    (hq : M.mem q P) (hr : M.mem r P) (l : M.atPair L r q)
    (h : decision M δ P L D i q y) : decision M δ P L D i r y := by
  have t (s) (hs : M.mem s P) (p : M.atPair L s r) :=
    o.transitive _ _ _ hs hr hq p l
  rcases h with e|⟨z,a,u,v,k⟩|⟨b,c⟩
  · exact .inl fun s z hs p => e s z hs (t s hs p)
  · exact .inr (.inl ⟨z,a,offers_stronger o hq hr l u,offers_stronger o hq hr l v,k⟩)
  · exact .inr (.inr ⟨offers_stronger o hq hr l b,fun s z hs p => c s z hs (t s hs p)⟩)

theorem dense_decisions (o : OrderOn M P L) (w : M.mem M.omega δ) (D i : M.obj)
    (hq : M.mem q P) :
    ∃ r y, M.mem r P ∧ M.atPair L r q ∧ M.mem y δ ∧ decision M δ P L D i r y := by
  by_cases h : ∃ p y, M.mem p P ∧ M.atPair L p q ∧ offers M δ P L D i p y
  · obtain ⟨p,y,hp,u,v⟩ := h
    by_cases b : ∃ r z, M.mem r P ∧ M.atPair L r p ∧ offers M δ P L D i r z ∧ ¬z = y
    · obtain ⟨r,z,hr,t,a,d⟩ := b
      exact ⟨r,y,hr,o.transitive _ _ _ hr hp hq t u,v.1,.inr (.inl
        ⟨z,y,a,offers_stronger o hp hr t v,d⟩)⟩
    · exact ⟨p,y,hp,u,v.1,.inr (.inr ⟨v,fun r z hr t a =>
        Classical.byContradiction fun d => b ⟨r,z,hr,t,a,d⟩⟩)⟩
  · exact ⟨q,_,hq,o.refl _ hq,w,.inl fun r z hr p a => h ⟨r,z,hr,p,a⟩⟩

end IU13B1.Dom
