import IU4103Enumerate
set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace IU4103
open IU4102 Form
universe u
variable {V : Type u} [Membership V V]
variable {a b c d e f g h i j k l m n p q r s t u' v w x y z : V}
variable {Q θ R C D J U S T Z W B : V}
variable {A X Y O P I : V}

def firstOn (a : V) (P : V → Prop) (i : V) := i ∈ a ∧ P i ∧ ∀ j, j ∈ i → ¬ P j

theorem firstExists (H : ZF V) (oa : ord a) (P : V → Prop) (p : F) (s : Nat → V)
    (ev : ∀ i, sat p (push i s) ↔ P i) (h : ∃ i, i ∈ a ∧ P i) : ∃ i, firstOn a P i := by
  obtain ⟨D,d⟩ := sep H a P p s ev
  obtain ⟨i,ia,pi⟩ := h
  obtain ⟨j,jd,m⟩ := H.2.1 D (fun e => e i ((d i).mpr ⟨ia,pi⟩))
  obtain ⟨ja,pj⟩ := (d _).mp jd
  exact ⟨j,ja,pj,fun k kj q => m k kj ((d k).mpr ⟨oa.1 _ ja _ kj,q⟩)⟩

theorem firstUnique (H : ZF V) (oa : ord a) {P : V → Prop}
    (hi : firstOn a P i) (hj : firstOn a P j) : i = j := by
  rcases comparable H oa hi.1 hj.1 with (k|k)|k
  · exact (hj.2.2 _ k hi.2.1).elim
  · exact k
  · exact (hi.2.2 _ k hj.2.1).elim

theorem injectIndex (H : ZF V) (oa : ord a) (P : V → V → Prop) (p : F) (s : Nat → V)
    (ev : ∀ x i, sat p (push i (push x s)) ↔ P x i)
    (hit : ∀ x, x ∈ X → ∃ i, i ∈ a ∧ P x i)
    (apart : ∀ x y i, x ∈ X → y ∈ X → i ∈ a → P x i → P y i → x = y) :
    emb (el X) (el a) := by
  let r := ex (both (pairF 1 2 0) (both (.mem 0 3)
    (both (stepF p 2 0 4) (.all (.imp (.mem 0 1) (.imp (stepF p 3 0 5) .bot))))))
  have e (x z : V) : sat r (push z (push x (push a s))) ↔
      ∃ i, pair z x i ∧ firstOn a (P x) i := by
    simp only [r,exS,andS,pairS,firstOn,Not,stepS,stepAt,sat,push,Nat.add_comm 4,
      Nat.add_comm 5,ev]
  obtain ⟨f,g,k⟩ := makeGraph (A:=el X) (B:=el a) H ⟨X,fun _ => Iff.rfl⟩
    (fun x i => firstOn a (P x) i) r (push a s) e (fun _ _ _ m => m.1) (by
      intro x hx
      obtain ⟨i,u⟩ := firstExists H oa (P x) p (push x s) (ev x) (hit x hx)
      exact ⟨i,fun _ => ⟨fun t => firstUnique H oa t u,fun b' => b'.symm ▸ u⟩⟩)
  refine ⟨f,g,?_⟩
  intro x y i a' b'
  obtain ⟨u,ia,v,_⟩ := (k x i).mp a'
  obtain ⟨l,_,m,_⟩ := (k y i).mp b'
  exact apart _ _ _ u l ia v m

def follows (D : V → V → V → Prop) (w r : V) :=
  maps r w w ∧ ∀ i, i ∈ w → ∀ h, past r i h → ∀ y, val r i y → D i h y

theorem runEq (H : ZF V) (ow : ord w) {D : V → V → V → Prop} (fn : stepFn D w w)
    (p : follows D w r) (q : follows D w s) : r = s := by
  apply Classical.byContradiction
  intro ne
  have bad' : ∃ i, i ∈ w ∧ ∃ x, val r i x ∧ ¬ val s i x := by
    apply Classical.byContradiction
    intro n'
    have incl {i x : V} (v : val r i x) : val s i x :=
      Classical.byContradiction fun k => n' ⟨i,(typed p.1 v).1,x,v,k⟩
    apply ne
    refine graphEq H p.1 q.1 (fun i x => ⟨incl,?_⟩)
    intro v
    obtain ⟨y,l⟩ := total p.1 (typed q.1 v).1
    exact unique q.1 (incl l) v ▸ l
  obtain ⟨i,iw,⟨x,vx,nv⟩,m⟩ := firstExists H ow (fun i => ∃ x, val r i x ∧ ¬ val s i x)
    (ex (both (valF 2 1 0) (.imp (valF 3 1 0) .bot))) (push r (fun _ => s))
    (by intro; simp only [exS,andS,valS,sat,Not,push]) bad'
  obtain ⟨h,k⟩ := pastExists H r i
  have g := pastMaps p.1 (ow.1 i iw) k
  have l : past s i h := by
    refine pastEq H q.1 g ?_
    intro a ha
    obtain ⟨j,z,ji,_,e⟩ := g.1 _ ha
    have v : val s j z := Classical.byContradiction fun t' =>
      m j ji ⟨z,⟨a,pastSub k a ha,e⟩,t'⟩
    obtain ⟨b,hb,d⟩ := v
    exact pairEq H d e ▸ hb
  obtain ⟨y,vy⟩ := total q.1 iw
  obtain ⟨z,_,u⟩ := fn i iw h g
  have xz := (u x (typed p.1 vx).2).mp (p.2 _ iw _ k _ vx)
  have yz := (u y (typed q.1 vy).2).mp (q.2 _ iw _ l _ vy)
  exact nv ((yz.trans xz.symm) ▸ vy)
end IU4103
