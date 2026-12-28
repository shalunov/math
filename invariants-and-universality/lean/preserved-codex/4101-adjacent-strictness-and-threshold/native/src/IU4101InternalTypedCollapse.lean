import IU4101InternalPathForcing
set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace IU4101InternalCollapse
open IU4102 IU4103 IU4103.Form
universe u
variable {V : Type u} [Membership V V]

def TypedPartial (w A T p : V) : Prop :=
  Condition w A p ∧ ∀ i x : V, val p i x → val T i x

def typedPartialF (w A T p : Nat) : IU4102.F :=
  both (ex (both (.mem 0 (w+1)) (mapsF (p+1) 0 (A+1))))
    (.all (.all (.imp (valF (p+2) 1 0) (valF (T+2) 1 0))))

theorem typedPartialS (s : Nat → V) (w A T p : Nat) :
    sat (typedPartialF w A T p) s ↔ TypedPartial (s w) (s A) (s T) (s p) := by
  simp only [typedPartialF,TypedPartial,Condition,andS,exS,sat,mapsS,valS,push]

theorem typedConditions_exist (H : ZF V) (w A T : V) (hw : omega w) :
    ∃ P : V, ∀ p, p ∈ P ↔ TypedPartial w A T p := by
  obtain ⟨B,hB⟩ := conditions_exist H w A hw
  obtain ⟨P,hP⟩ := sep H B (TypedPartial w A T)
    (typedPartialF 1 2 3 0) (push w (push A fun _ => T))
    (by intros; simp only [typedPartialS,push])
  exact ⟨P,fun i => (hP i).trans ⟨And.right,fun t => ⟨(hB i).mpr t.1,t⟩⟩⟩

theorem typedExtend (H : ZF V) {w A T p k j b : V}
    (pm : maps p k A) (pt : ∀ i x, val p i x → val T i x)
    (kj : sub k j) (jw : sub j w)
    (bm : maps b w A) (bt : ∀ i x, val b i x → val T i x) :
    ∃ q, maps q j A ∧ sub p q ∧ ∀ i x, val q i x → val T i x := by
  classical
  let R (i x : V) : Prop := val p i x ∨ (i ∉ k ∧ val b i x)
  have out (i x : V) (_ : i ∈ j) (r : R i x) : x ∈ A :=
    r.elim (fun h => (typed pm h).2) (fun h => (typed bm h.2).2)
  have fn (i : V) (ij : i ∈ j) : ∃ x, ∀ y, R i y ↔ y = x := by
    by_cases ik : i ∈ k
    · obtain ⟨x,hx⟩ := pm.2 i ik
      exact ⟨x,fun y => ⟨fun r => r.elim (hx y).mp (fun h => (h.1 ik).elim),
        fun e => .inl ((hx y).mpr e)⟩⟩
    · obtain ⟨x,hx⟩ := bm.2 i (jw i ij)
      exact ⟨x,fun y => ⟨fun r => r.elim (fun h => (ik (typed pm h).1).elim)
        (fun h => (hx y).mp h.2),fun e => .inr ⟨ik,(hx y).mpr e⟩⟩⟩
  obtain ⟨q,hq,read⟩ := makeGraph (A := el j) (B := el A) H
    ⟨j,fun _ => Iff.rfl⟩ R
    (ex (both (pairF 1 2 0) (alt (valF 3 2 0)
      (both (.imp (.mem 2 4) .bot) (valF 5 2 0)))))
    (push p (push k fun _ => b))
    (by intros; simp only [R,exS,andS,orS,pairS,valS,sat,push]) out fn
  refine ⟨q,hq,?_,fun i x h => ((read i x).mp h).2.elim (pt i x) (fun e => bt i x e.2)⟩
  intro z hz
  obtain ⟨i,x,ik,_,e⟩ := pm.1 z hz
  obtain ⟨z',zq,e'⟩ := (read i x).mpr ⟨kj i ik,.inl ⟨z,hz,e⟩⟩
  exact pairEq H e' e ▸ zq

theorem typedAppend (H : ZF V) {A T p q k j x : V}
    (pm : maps p k A) (pt : ∀ i y, val p i y → val T i y)
    (sj : succ k j) (xa : x ∈ A) (tx : val T k x) (row : appendAt p k x q) :
    maps q j A ∧ sub p q ∧ ∀ i y : V, val q i y → val T i y := by
  refine ⟨appendMaps H pm sj xa row,fun z hz => (row z).mpr (.inl hz),?_⟩
  rintro i y ⟨z,zq,zip⟩
  rcases (row z).mp zq with zp|e
  · exact pt i y ⟨z,zp,zip⟩
  · obtain ⟨rfl,rfl⟩ := pairInj zip e
    exact tx

theorem typed_domain_dense (H : ZF V) {w A T p n b : V}
    (hw : omega w) (pt : TypedPartial w A T p) (nw : n ∈ w)
    (bm : maps b w A) (bt : ∀ i x, val b i x → val T i x) :
    ∃ q, TypedPartial w A T q ∧ sub p q ∧ ∃ x, val q n x := by
  obtain ⟨⟨k,kw,pm⟩,pt'⟩ := pt
  have ow := omegaOrd H hw
  rcases compareOrd H (ordMember ow nw) (ordMember ow kw) with (nk|eq)|kn
  · exact ⟨p,⟨⟨k,kw,pm⟩,pt'⟩,fun _ h => h,total pm nk⟩
  · subst n
    obtain ⟨j,jw,s⟩ := hw.1.2 k kw
    obtain ⟨q,qm,inc,qt⟩ := typedExtend H pm pt'
      (fun i ik => (s i).mpr (.inl ik)) (ow.1 j jw) bm bt
    exact ⟨q,⟨⟨j,jw,qm⟩,qt⟩,inc,total qm (succMem s)⟩
  · obtain ⟨j,jw,s⟩ := hw.1.2 n nw
    obtain ⟨q,qm,inc,qt⟩ := typedExtend H pm pt'
      (fun i ik => (s i).mpr (.inl (ow.2 n nw k kn i ik))) (ow.1 j jw) bm bt
    exact ⟨q,⟨⟨j,jw,qm⟩,qt⟩,inc,total qm (succMem s)⟩

theorem typed_range_dense (H : ZF V) {w A T p x b : V}
    (hw : omega w) (pt : TypedPartial w A T p) (xa : x ∈ A)
    (bm : maps b w A) (bt : ∀ i y, val b i y → val T i y)
    (available : ∀ k : V, k ∈ w → ∃ n : V, n ∈ w ∧ le k n ∧ val T n x) :
    ∃ q, TypedPartial w A T q ∧ sub p q ∧ ∃ n, n ∈ w ∧ val q n x := by
  obtain ⟨⟨k,kw,pm⟩,pt'⟩ := pt
  have ow := omegaOrd H hw
  obtain ⟨n,nw,kn,tx⟩ := available k kw
  obtain ⟨r,rm,pr,rt⟩ := typedExtend H pm pt' (subOfLe (ordMember ow nw) kn) (ow.1 n nw) bm bt
  obtain ⟨j,jw,s⟩ := hw.1.2 n nw
  obtain ⟨q,hq⟩ := appendExists H r n x
  obtain ⟨qm,rq,qt⟩ := typedAppend H rm rt s xa tx hq
  obtain ⟨z,zq⟩ := pairExists H n x
  exact ⟨q,⟨⟨j,jw,qm⟩,qt⟩,fun y hy => rq y (pr y hy),n,nw,
    ⟨z,(hq z).mpr (.inr zq),zq⟩⟩


theorem typed_collapse_union (H : ZF V) {w A T F : V} (hw : omega w)
    (legal : ∀ p : V, p ∈ F → TypedPartial w A T p)
    (directed : ∀ p q : V, p ∈ F → q ∈ F → ∃ r, r ∈ F ∧ sub p r ∧ sub q r)
    (domain_hits : ∀ n : V, n ∈ w → ∃ p x : V, p ∈ F ∧ val p n x) :
    ∃ g : V, maps g w A ∧
      (∀ n x : V, val g n x ↔ ∃ p : V, p ∈ F ∧ val p n x) ∧
      ∀ n x : V, val g n x → val T n x := by
  obtain ⟨g,hg⟩ := H.2.2.2.2.1 F
  have read (n x : V) : val g n x ↔ ∃ p : V, p ∈ F ∧ val p n x := by
    constructor
    · rintro ⟨z,hz,zz⟩
      obtain ⟨p,pf,zp⟩ := (hg z).mp hz
      exact ⟨p,pf,z,zp,zz⟩
    · rintro ⟨p,pf,z,zp,zz⟩
      exact ⟨z,(hg z).mpr ⟨p,pf,zp⟩,zz⟩
  refine ⟨g,⟨?_,?_⟩,read,?_⟩
  · intro z hz
    obtain ⟨p,pf,zp⟩ := (hg z).mp hz
    obtain ⟨k,kw,mp⟩ := (legal p pf).1
    obtain ⟨n,y,nk,ya,zz⟩ := mp.1 z zp
    exact ⟨n,y,(omegaOrd H hw).1 k kw n nk,ya,zz⟩
  · intro n nw
    obtain ⟨p,y,pf,py⟩ := domain_hits n nw
    refine ⟨y,fun x => ⟨fun gx => ?_,fun e => (read n x).mpr ⟨p,pf,e.symm ▸ py⟩⟩⟩
    obtain ⟨q,qf,qx⟩ := (read n x).mp gx
    obtain ⟨r,rf,pr,qr⟩ := directed p q pf qf
    obtain ⟨_,_,mr⟩ := (legal r rf).1
    exact unique mr (valSub qr qx) (valSub pr py)
  · intro n x v
    obtain ⟨p,pf,h⟩ := (read n x).mp v
    exact (legal p pf).2 n x h

end IU4101InternalCollapse
