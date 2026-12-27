import IU611PointSound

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

def Certifies (M : Sets.{u}) (r p : M.obj) (A : Prop) :=
  ∀ x y, M.atPair p x y → (M.atPair r x y ↔ A)

theorem pointRoot (hc : Cantor M c) (pa : Pairs M c a) (co : Conditions M u a g)
    (code : ReadsGraph M c r B d t l f n) (ou : OD M u u B) (tab : Table M d t l f n g t b)
    (hp : M.mem p g) (e : M.atPair p x y) :
    M.atPair r x y ↔ ∃ q, M.mem q g ∧ M.sub q p ∧ M.atPair q x y ∧ M.atPair b M.empty q := by
  obtain ⟨hx,hy⟩ := (pa.sub ((co _).mp hp).1).get e
  obtain ⟨w,h⟩ := zipExists ((hc _).mp hx) ((hc _).mp hy)
  obtain ⟨_,v⟩ := evaluationExists code.2.2 w
  rw [←code.correct hx hy h v]
  exact pointAll hc pa co code ou tab _ code.2.2.2.1 _ _ _ _ _ hp e h v

theorem certifiedHit {Z : Prop} {a' : M.obj → Prop} (m : Meets M g a')
    (hc : Cantor M c) (pa : Pairs M c a) (co : Conditions M u a g)
    (code : ReadsGraph M c r B d t l f n) (ou : OD M u u B) (tab : Table M d t l f n g t b)
    (hp : M.mem p g) (a'p : a' p) (k : Certifies M r p Z) :
    Hit M g a' (M.atPair b M.empty) ↔ Z := by
  constructor
  · rintro ⟨q,hq,w,u⟩
    obtain ⟨_,hi,_,ip,iq⟩ := m.joint hp hq a'p w
    obtain ⟨_,e,_⟩ := z.foundation _ ((co _).mp hi).2.1
    obtain ⟨_,_,_,_,rfl⟩ := pa _ (((co _).mp hi).1 _ e)
    exact (k _ _ (ip _ e)).mp ((pointRoot hc pa co code ou tab hq (iq _ e)).mpr
      ⟨_,hq,fun _ t => t,iq _ e,u⟩)
  intro z'
  apply Classical.byContradiction
  intro no
  obtain ⟨q,hq,w,opp⟩ := (negHit m (B:=M.atPair b M.empty) (by repeat' foStep)).mpr no
  obtain ⟨_,hi,_,ip,iq⟩ := m.joint hp hq a'p w
  obtain ⟨_,e,_⟩ := z.foundation _ ((co _).mp hi).2.1
  obtain ⟨_,_,_,_,rfl⟩ := pa _ (((co _).mp hi).1 _ e)
  obtain ⟨_,hl,l,_,v⟩ := (pointRoot hc pa co code ou tab hi e).mp ((k _ _ (ip _ e)).mpr z')
  exact opp _ hl (fun _ e => iq _ (l _ e)) _ hl (fun _ t => t) v

theorem correlatedTruth {Z : Prop} (code : ReadsGraph M c r u d t l f n) (hc : Cantor M c)
    (ha : M.isTrans a) (hu : Inner M a u) {C R B G P U : (model ha).obj}
    (ou : @OD (model ha) (modelZF ha) U U ⟨u,hu⟩)
    (k : Restricts (inc ha) c r C R) (pairs : Pairs (model ha) C B)
    (co : @Conditions (model ha) (modelZF ha) U B G) (hp : (model ha).mem P G)
    (cert : Certifies (model ha) R P Z) {A : (model ha).obj → Prop}
    (m : Meets (model ha) G A) (tr : Traceable (inc ha) G A) (ap : A P)
    (hx : M.mem x c) (hy : M.mem y c) (read : Records (inc ha) G A x y) :
    M.atPair r x y ↔ Z := by
  haveI : ZF (model ha) := modelZF ha
  obtain ⟨D,T,L,F,H,h,ed,et,el,ef,en⟩ := code.restrict ha hu k
  obtain ⟨V,tab⟩ := tableExists h.2.2 G
  rw [←ed,←et,←el,←ef,←en] at code
  exact (packetTruth m tr read hc hx hy code h.2.2 tab).symm.trans
    (certifiedHit m k.1 pairs co h ou tab hp ap cert)

end IU611.Fusion
