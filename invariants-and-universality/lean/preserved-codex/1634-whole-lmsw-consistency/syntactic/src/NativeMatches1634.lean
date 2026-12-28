import NativeCertificates1634

/-! Equality reflection and closure on arbitrary coded posets. The middle
name of a composite need not lie in either endpoint's transitive hull. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
namespace IU1634.Native
open IU16410 (ZFCModel)
open IU16410.ZFCModel IU11121.Forcing
variable {V : ZFCModel.{0}} {P : Poset V} {p q x y z : V.obj}

theorem Linked.valid (h : Linked P p x y) : P.valid p := by
  obtain ⟨_,_,u,_⟩ := h
  exact u.1

theorem Linked.mono (h : Linked P p x y) (l : Refines P q p) : Linked P q x y := by
  obtain ⟨t,d,w,r⟩ := h
  exact ⟨t,d,l.trans w,r⟩

theorem Linked.step (h : Linked P p x y) :
    Forward P (Linked P) p x y ∧ Forward P (Linked P) p y x := by
  obtain ⟨t,d,l,k,j⟩ := h
  constructor
  · intro q a u e
    obtain ⟨w,b,z,m,g⟩ := (k _ _ _ j).1 _ _ (u.trans l) e
    exact ⟨_,_,z,m,w,d,self z.1,k,g⟩
  · intro q a u e
    obtain ⟨w,b,z,m,g⟩ := (k _ _ _ j).2 _ _ (u.trans l) e
    exact ⟨_,_,z,m,w,d,self z.1,k,g⟩

theorem link_self (c : Coded V P) (h : P.valid p) : Linked P p x x := by
  let R : V.obj → V.obj → V.obj → Prop := fun _ a b => a = b
  apply coinduct c (R:=R) (fun _ a b => DP.eq a b) _ h rfl
  rintro q a _ _ (rfl : a = _)
  constructor <;> exact fun _ _ l e => ⟨_,_,self l.1,e,rfl⟩

theorem Linked.sym (c : Coded V P) (h : Linked P p x y) : Linked P p y x := by
  let R : V.obj → V.obj → V.obj → Prop := fun t a b => Linked P t a b ∨ Linked P t b a
  have d : Internal3 V R := fun u a b => (linkDP c u a b).either (linkDP c u b a)
  have f {t a b} (v : Forward P (Linked P) t a b) : Forward P R t a b := by
    intro q z l e
    obtain ⟨_,_,r,m,s⟩ := v _ _ l e
    exact ⟨_,_,r,m,.inl s⟩
  apply coinduct c d _ h.valid (Or.inr h)
  rintro t a b _ (l|l)
  · exact ⟨f l.step.1,f l.step.2⟩
  · exact ⟨f l.step.2,f l.step.1⟩

theorem Linked.trans (c : Coded V P) (h : Linked P p x y) (k : Linked P p y z) :
    Linked P p x z := by
  let R : V.obj → V.obj → V.obj → Prop :=
    fun t a b => ∃ w, Linked P t a w ∧ Linked P t w b
  have d : Internal3 V R := by
    intro X C t a b u i j
    apply DP.some
    exact (linkDP c u.up i.up (DF.here _)).both (linkDP c u.up (DF.here _) j.up)
  have f {t a b w} (l : Linked P t a w) (r : Linked P t w b) : Forward P R t a b := by
    intro q m u e
    obtain ⟨v,n,g,o,i⟩ := l.step.1 _ _ u e
    obtain ⟨s,j,z,b',a'⟩ := r.step.1 _ _ (g.trans u) o
    exact ⟨s,j,z.trans g,b',n,i.mono z,a'⟩
  apply coinduct c d _ h.valid (show R p x z from ⟨y,h,k⟩)
  rintro t a b _ ⟨w,i,j⟩
  exact ⟨f i j,f (j.sym c) (i.sym c)⟩

theorem link_iff (c : Coded V P) :
    Linked P p x y ↔ P.valid p ∧ Matches P p x y := by
  constructor
  · rintro ⟨_,_,l,d,h⟩
    exact ⟨l.1,.coded l d h⟩
  · rintro ⟨hp,h⟩
    induction h with
    | same => exact link_self c hp
    | coded l d h => exact ⟨_,_,l,d,h⟩
    | flip _ ih => exact (ih hp).sym c
    | chain _ _ i j => exact (i hp).trans c (j hp)

theorem link_of_forward (c : Coded V P) (hp : P.valid p)
    (h : Forward P (Linked P) p x y) (k : Forward P (Linked P) p y x) :
    Linked P p x y := by
  let R : V.obj → V.obj → V.obj → Prop :=
    fun t a b => Linked P t a b ∨ (t = p ∧ a = x ∧ b = y)
  have d : Internal3 V R := fun u a b => (linkDP c u a b).either
    ((DP.eq u (DF.const _ p)).both ((DP.eq a (DF.const _ x)).both (DP.eq b (DF.const _ y))))
  have f {t a b} (v : Forward P (Linked P) t a b) : Forward P R t a b := by
    intro q z l e
    obtain ⟨_,_,r,m,s⟩ := v _ _ l e
    exact ⟨_,_,r,m,.inl s⟩
  apply coinduct c d _ hp (show R p x y from .inr ⟨rfl,rfl,rfl⟩)
  rintro t a b _ (u|⟨rfl,rfl,rfl⟩)
  · exact ⟨f u.step.1,f u.step.2⟩
  · exact ⟨f h,f k⟩

theorem inNameDP (c : Coded V P) : Internal3 V (InName P) := by
  intro X C p x y i j k
  have d : DP C (fun t => ∃ a, Entry P (p t) a (y t) ∧ Linked P (p t) (x t) a) := by
    apply DP.some
    exact (entryDP c i.up (DF.here _) k.up).both (linkDP c i.up j.up (DF.here _))
  apply d.congr
  intro t
  constructor
  · rintro ⟨a,h,r⟩
    exact ⟨a,h,((link_iff c).mp r).2⟩
  · rintro ⟨a,⟨b,l,e⟩,u⟩
    exact ⟨a,⟨b,l,e⟩,(link_iff c).mpr ⟨l.1,u⟩⟩

end IU1634.Native
