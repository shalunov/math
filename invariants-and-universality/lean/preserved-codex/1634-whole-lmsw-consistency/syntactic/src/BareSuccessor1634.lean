import BareCardinal1634
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2400000

namespace IU1634.Bare
open IU16410 (Sets push)
open IU16410.CohenRealization.Weak
open IU1634.Syntax (OrdinaryZFC)
variable {M : Sets.{0}} (h : OrdinaryZFC M) {A B S a b k : M.obj}
include h

theorem reverse (p : M.Equinum A B) : M.Equinum B A := by
  obtain ⟨f,fm,fi,fo⟩ := p
  let R : Relation M := fun s x y => M.atPair (s 0) y x
  have d : Coded M R := fun ι x y => D.atPair h.toValOperations (ι 0) y x
  have tot (x) (hx : M.mem x B) : ∃! y, R (env f) x y := by
    obtain ⟨y,hy,rfl⟩ := fo x hx
    refine ⟨y,(fm.2 _ hy).2,?_⟩
    intro z e
    obtain ⟨hz,_,eq⟩ := weak_map_fields h.toValOperations fm e
    exact fi _ _ hz hy eq
  obtain ⟨g,gr,r⟩ := functional_graph h.toFragment B A d (env f) tot
    (fun _ _ _ e => (weak_map_fields h.toValOperations fm e).1)
  have gm := gr.toMap h.toValOperations
  have right (x) (hx : M.mem x B) :=
    (weak_map_fields h.toValOperations fm ((r _ hx _).mp (gm.2 _ hx).2)).2.2
  exact ⟨g,gm,fun _ _ hx hy e => (right _ hx).symm.trans
    ((congrArg (M.app f) e).trans (right _ hy)),fun x hx =>
      ⟨_,(fm.2 _ hx).1,gr.app_eq h.toValOperations ((r _ (fm.2 _ hx).1 x).mpr (fm.2 _ hx).2)⟩⟩

theorem least (P : M.obj → Prop) (s : Nat → M.obj) {R : (Nat → M.obj) → Prop}
    (d : D M R) (eq : ∀ x, R (push x s) ↔ P x) (o : M.Ordinal a) (p : P a) :
    ∃ x, M.Ordinal x ∧ P x ∧ ∀ y, M.mem y x → ¬ P y := by
  obtain ⟨T,t⟩ := cut h.toFragment (M.succ a) s R d
  have r (x) : M.mem x T ↔ M.mem x (M.succ a) ∧ P x :=
    (t x).trans (and_congr_right fun _ => eq _)
  have m := (r a).mpr ⟨(weak_mem_succ h.toFragment _ _).mpr (.inr rfl),p⟩
  obtain ⟨x,hx,w⟩ := h.foundation T (nonempty_ne h.toFragment m)
  obtain ⟨u,e⟩ := (r x).mp hx
  exact ⟨x,ord_down (ord_succ h o) u,e,fun _ j n =>
    w _ j ((r _).mpr ⟨(ord_succ h o).1 _ u _ j,n⟩)⟩

theorem card_of (A : M.obj) : ∃ c, M.Card c ∧ M.Equinum c A := by
  obtain ⟨b,bo,p⟩ := h.choice A
  obtain ⟨c,co,k,m⟩ := least h (fun x => M.Equinum x A) (env A) (equiD h 0 1)
    (fun _ => Iff.rfl) bo (reverse h p)
  exact ⟨c,⟨co,fun x hx e => m x hx (compose h e k)⟩,k⟩

theorem cantor (e : M.Equinum k (M.power A)) (u : M.sub k A) : False := by
  obtain ⟨f,fm,_,fo⟩ := e
  obtain ⟨S,s⟩ := cut h.toFragment k (env f)
    (fun t => ∃ y, M.atPair (t 1) (t 0) y ∧ ¬M.mem (t 0) y)
    (D.some ((D.atPair h.toValOperations 2 1 0).both (D.atom _ 1 0).neg))
  have sub : M.sub S A := fun x hx => u x ((s _).mp hx).1
  obtain ⟨x,hx,eq⟩ := fo _ ((h.power_spec _ _).mpr sub)
  have no : ¬ M.mem x S := by
    intro k
    obtain ⟨_,y,p,m⟩ := (s _).mp k
    have r : y = S := (weak_map_fields h.toValOperations fm p).2.2.symm.trans eq
    exact m (r.symm ▸ k)
  exact no ((s x).mpr ⟨hx,S,eq ▸ (fm.2 _ hx).2,no⟩)

theorem strict (e : M.Equinum k (M.power A)) (u : M.Ordinal k)
    (o : M.Ordinal b) (m : M.sub b A) : M.mem b k := by
  rcases weak_compare_ord h.toFragment o u with rfl|lt|gt
  · exact (cantor h e m).elim
  · exact lt
  · exact (cantor h e (fun _ r => m _ (o.1 _ gt _ r))).elim

theorem next_exists (o : M.Ordinal a) : ∃ b, M.Next a b := by
  obtain ⟨k,c,e⟩ := card_of h (M.power a)
  obtain ⟨i,io,⟨ic,w⟩,m⟩ := least h (fun b => M.Card b ∧ M.mem a b) (env a)
    ((cardD h 0).both (D.atom M 1 0)) (fun _ => Iff.rfl) c.1
      ⟨c,strict h e c.1 o (fun _ h => h)⟩
  exact ⟨i,ic,w,fun x cx xh => larger h io cx.1 (fun j => m _ j ⟨cx,xh⟩)⟩

theorem infD (w i : Nat) : D M (fun s => M.Card (s i) ∧ (s i = s w ∨ M.mem (s w) (s i))) :=
  (cardD h i).both ((D.equal M i w).either (D.atom M w i))

theorem least_upper (S : M.obj) (o : ∀ a, M.mem a S → M.Ordinal a) :
    ∃ k, M.InfiniteCard k ∧ (∀ a, M.mem a S → M.mem a k) ∧
      ∀ b, M.mem b k → M.InfiniteCard b → ¬∀ a, M.mem a S → M.mem a b := by
  let A := M.sUnion (M.pair M.omega (M.sUnion S))
  obtain ⟨k,c,e⟩ := card_of h (M.power A)
  have w : M.mem M.omega k := strict h e c.1 (omega_ord h) (fun _ m =>
    (h.union_spec _ _).mpr ⟨_,(h.pair_spec _ _ _).mpr (.inl rfl),m⟩)
  have up (a) (m : M.mem a S) : M.mem a k := strict h e c.1 (o a m) (fun _ l =>
    (h.union_spec _ _).mpr ⟨_,(h.pair_spec _ _ _).mpr (.inr rfl),(h.union_spec _ _).mpr ⟨_,m,l⟩⟩)
  have d : D M (fun s => (M.Card (s 0) ∧ (s 0 = s 1 ∨ M.mem (s 1) (s 0))) ∧
      ∀ a, M.mem a (s 2) → M.mem a (s 0)) := by
    apply D.both (infD h 1 0)
    weak16410
  obtain ⟨b,_,⟨i,j⟩,m⟩ := least h (fun b => M.InfiniteCard b ∧ ∀ a, M.mem a S → M.mem a b)
    (push M.omega (env S)) d (fun _ => Iff.rfl) c.1 ⟨⟨c,.inr w⟩,up⟩
  exact ⟨b,i,j,fun _ u v r => m _ u ⟨v,r⟩⟩

end IU1634.Bare
