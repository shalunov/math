import IU611Filters

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option maxRecDepth 5500
open IU16410
noncomputable section
namespace IU611.Fusion
universe u
open IU611.L IU611.Martin IU611.Hjorth
variable {M N : Sets.{u}} [z : ZF M] [zn : ZF N]
variable {α : Type u} {E : Context M α}
variable {a b c d e f g h i j k l m n p q r s t v w x y u B : M.obj}
variable {J : Inclusion N M} {A B' C D F G H I K L' P Q R S T U V W X Y : N.obj}

structure Projection (M : Sets.{u}) (g h : M.obj) (R : M.obj → M.obj → Prop) : Prop where
  formula : DefRel M R
  weak : ∀ p q v, M.mem p g → M.mem q h → M.mem v h → M.sub q v → R p q → R p v
  strong : ∀ p q v, M.mem p g → M.mem q g → M.mem v h → M.sub p q → R q v → R p v
  small : ∀ p, M.mem p g → ∃ q, M.mem q h ∧ R p q ∧ ∀ v, M.mem v h → R p v → M.sub q v
  lift : ∀ p d, M.mem p g → Dense M h d →
    ∃ q v, M.mem q g ∧ M.sub q p ∧ M.mem v d ∧ R q v

def Image (M : Sets.{u}) (g : M.obj) (R : M.obj → M.obj → Prop) (a : M.obj → Prop)
    (p : M.obj) := Hit M g a (fun q => R q p)

variable {rel : N.obj → N.obj → Prop} {a' : N.obj → Prop}

omit z in
theorem Projection.meets (k : Projection N G H rel) (h : Meets N G a') :
    Meets N H (Image N G rel a') := by
  constructor
  · rintro p q hp hq ⟨_,m,v,r⟩ l
    exact ⟨_,m,v,k.weak _ _ _ m hp hq l r⟩
  · rintro p q hp hq ⟨_,m,v,r⟩ ⟨_,l,u,s⟩
    obtain ⟨_,e,x,i,j⟩ := h.joint m l v u
    obtain ⟨_,t,b,w⟩ := k.small _ e
    exact ⟨_,t,⟨_,e,x,b⟩,w _ hp (k.strong _ _ _ e m hp i r),w _ hq (k.strong _ _ _ e l hq j s)⟩
  intro d hd
  obtain ⟨b,hb⟩ := separate G (P:=fun q => ∃ v, N.mem v d ∧ rel q v)
    (by repeat' first | apply two k.formula | foStep)
  have dense : Dense N G b := by
    refine ⟨fun _ t => ((hb _).mp t).1,?_⟩
    intro p hp
    obtain ⟨_,_,l,q,r,t⟩ := k.lift p d hp hd
    exact ⟨_,(hb _).mpr ⟨l,_,r,t⟩,q⟩
  obtain ⟨_,l,q⟩ := h.dense _ dense
  obtain ⟨m,_,x,t⟩ := (hb _).mp l
  exact ⟨_,x,_,m,q,t⟩

theorem Projection.traced (k : Projection N G H rel) (t : Traceable J G a') :
    Traceable J H (Image N G rel a') := by
  obtain ⟨b,m⟩ := t
  -- Traced puts the test index first, so store the transposed graph.
  obtain ⟨s,h⟩ := edges H G (R:=fun p q => rel q p)
    (by apply L.D.binary;apply two k.formula <;> repeat' foStep)
  obtain ⟨x,w⟩ := separate (J.up H) (P:=Traced M (J.up G) b (J.up s))
    (by unfold Traced;repeat' foStep)
  refine ⟨x,?_⟩
  intro p hp
  rw [w,and_iff_right (J.mem.mpr hp),←traceHit m]
  exact exists_congr fun q => and_congr_right fun hq =>
    and_congr Iff.rfl (h _ _ hp hq).symm

theorem actualFilter (dc : DCR M) (hc : Cantor M c) (h : SmallUp J G)
    (k : SmallUp J (N.power G)) (hp : N.mem P G) :
    ∃ A, Meets N G A ∧ Traceable J G A ∧ A P := by
  obtain ⟨t,l,u⟩ := allDenseExists G
  have d (b) (m : M.mem b (J.up t)) : Dense M (J.up G) b := by
    obtain ⟨_,e,rfl⟩ := (J.members _ _).mp m
    exact denseUp J ((l _).mp e)
  obtain ⟨_,f⟩ := genericChain dc hc (atMostTrans h (omegaSmall M))
    (SmallUp.sub J k u) d (J.mem.mpr hp)
  exact ⟨_,chainMeets l f,traceVisits _ _ _ f.1,_,z.infinity.1.1,
    by rw [f.2.1];exact fun _ m => m⟩

end IU611.Fusion
