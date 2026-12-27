import DyadicAE
import Statement872
import MatchWords

/-!
Finite Markov inequality in a set model. A fiber which fails the price
test admits an injection in the opposite direction. The fiber injections
are selected internally on the finite bank before product cancellation.
-/
namespace IU872.ZF.Ops.Model
universe u
variable {V : Type u} {M : Ops V} (h : M.Model)
variable {X Y B R p k l L : V}
set_option maxHeartbeats 3000000

/-- Extend a partial injection one point at a time. If there were no
unused value, its inverse would contradict the failed injection test. -/
theorem markov_reverse (dy : h.DFin Y) (no : ¬ ∃ g, M.Injects g X Y) :
    ∃ g, M.Injects g Y X := by
  let P := fun A => M.Sub A Y → ∃ g, M.Injects g A X
  refine h.df_ind dy P (by unfold P Sub Injects IsFun; zf_form)
    (fun _ => ⟨M.zero,⟨fun _ e => (h.empty e).elim,fun _ e => (h.empty e).elim⟩,
      fun _ _ _ e => (h.empty e).elim⟩) ?_ (fun _ e => e)
  intro A i D ih fresh add sub
  have ay : M.Sub A Y := fun _ a => sub _ ((add _).mpr (.inl a))
  obtain ⟨g,fg,inj⟩ := ih ay
  have spare : ∃ x, M.E x X ∧ ∀ j, ¬ M.App g j x := by
    apply Classical.byContradiction
    intro none
    have tot (x) (hx : M.E x X) :
        ∃ y, M.E y Y ∧ M.App g y x ∧ ∀ z, M.E z Y → M.App g z x → z = y := by
      have hit : ∃ y, M.App g y x :=
        Classical.byContradiction (fun miss => none ⟨x,hx,fun y gy => miss ⟨y,gy⟩⟩)
      obtain ⟨y,gy⟩ := hit
      exact ⟨y,ay _ (h.app_mem fg gy).1,gy,fun _ _ gz => inj _ _ _ gz gy⟩
    obtain ⟨r,fr,er⟩ := h.function X Y (fun x y => M.App g y x) (by zf_form) tot
    exact no ⟨r,fr,fun _ _ _ a b =>
      h.app_unique fg ((er _ _).mp a).2.2 ((er _ _).mp b).2.2⟩
  obtain ⟨x,hx,miss⟩ := spare
  let q := fun j t => M.App g j t ∨ (j = i ∧ t = x)
  have tot (j) (hj : M.E j D) : ∃ t, M.E t X ∧ q j t ∧ ∀ z, M.E z X → q j z → z = t := by
    rcases (add _).mp hj with old | rfl
    · obtain ⟨t,ht,gt,u⟩ := fg.2 _ old
      exact ⟨t,ht,.inl gt,fun _ _ a => u _ (a.resolve_right (fun b => fresh (b.1 ▸ old)))⟩
    · exact ⟨x,hx,.inr ⟨rfl,rfl⟩,fun _ _ a =>
        (a.resolve_left (fun b => fresh (h.app_mem fg b).1)).2⟩
  obtain ⟨r,fr,er⟩ := h.function D X q (by unfold q; zf_form) tot
  refine ⟨r,fr,?_⟩
  intro a b t ra rb
  rcases ((er _ _).mp ra).2.2 with ga | ⟨rfl,rfl⟩
  · rcases ((er _ _).mp rb).2.2 with gb | ⟨_,rfl⟩
    · exact inj _ _ _ ga gb
    · exact (miss _ ga).elim
  · exact (((er _ _).mp rb).2.2.resolve_left (miss _)).1.symm

/-- Internal finite choice for a first-order relation with bounded values. -/
private theorem markov_choose (db : h.DFin B) (W : V) (Q : V → V → Prop)
    (fo : M.FO (fun a : V × V => Q a.1 a.2))
    (ex : ∀ x, M.E x B → ∃ y, M.E y W ∧ Q x y) :
    ∃ F, M.IsFun F B W ∧ ∀ x y, M.App F x y → Q x y := by
  let P := fun A => M.Sub A B → ∃ F, M.IsFun F A W ∧ ∀ x y, M.App F x y → Q x y
  have form : M.FO P := by
    unfold P
    apply FO.imp
    · unfold Sub
      zf_form
    apply FO.ex
    apply FO.and
    · zf_form
    apply FO.all
    apply FO.all
    apply FO.imp
    · zf_form
    · exact FO.subst₂ (p := Q) fo (.prev .last) .last
  refine h.df_ind db P form
    (fun _ => ⟨M.zero,⟨fun _ e => (h.empty e).elim,fun _ e => (h.empty e).elim⟩,
      fun _ _ e => (h.empty e).elim⟩) ?_ (fun _ e => e)
  intro A i D ih fresh add sub
  obtain ⟨g,fg,ok⟩ := ih (fun _ e => sub _ ((add _).mpr (.inl e)))
  obtain ⟨v,hv,good⟩ := ex i (sub _ ((add _).mpr (.inr rfl)))
  let q := fun j t => M.App g j t ∨ j = i ∧ t = v
  have tot (j) (hj : M.E j D) : ∃ t, M.E t W ∧ q j t ∧ ∀ z, M.E z W → q j z → z = t := by
    rcases (add _).mp hj with old | rfl
    · obtain ⟨t,ht,gt,u⟩ := fg.2 _ old
      exact ⟨t,ht,.inl gt,fun _ _ a => u _ (a.resolve_right (fun b => fresh (b.1 ▸ old)))⟩
    · exact ⟨v,hv,.inr ⟨rfl,rfl⟩,fun _ _ a =>
        (a.resolve_left (fun b => fresh (h.app_mem fg b).1)).2⟩
  obtain ⟨r,fr,er⟩ := h.function D W q (by unfold q; zf_form) tot
  refine ⟨r,fr,?_⟩
  intro a t ra
  rcases ((er _ _).mp ra).2.2 with ga | ⟨rfl,rfl⟩
  · exact ok _ _ ga
  · exact good

private theorem markov_fibers (db : h.DFin B) (dy : h.DFin Y)
    (bad : ∀ x, M.E x B → ∀ C, (∀ y, M.E y C ↔ M.E y Y ∧ M.App R x y) →
      ¬ M.DPrice l C Y) :
    ∃ F, M.IsFun F B (M.pow (h.prod Y (h.prod (h.space l M.two) Y))) ∧
      ∀ x g, M.App F x g → ∃ C, (∀ y, M.E y C ↔ M.E y Y ∧ M.App R x y) ∧
        M.Injects g Y (h.prod (h.space l M.two) C) := by
  let L := h.space l M.two
  let W := M.pow (h.prod Y (h.prod L Y))
  let Q := fun x g => ∃ C H, (∀ y, M.E y C ↔ M.E y Y ∧ M.App R x y) ∧
    M.Cross L C H ∧ M.Injects g Y H
  have ex (x) (hx : M.E x B) : ∃ g, M.E g W ∧ Q x g := by
    obtain ⟨C,ec⟩ := h.sep Y (fun y => M.App R x y) (by zf_form)
    obtain ⟨g,ig⟩ := h.markov_reverse dy (fun e => bad _ hx C ec (h.dprice_iff.mpr e))
    refine ⟨g,h.pow.mpr ?_,C,h.prod L C,ec,fun _ => h.prod_iff,ig⟩
    intro z hz
    obtain ⟨y,t,hy,ht,rfl⟩ := ig.1.1 _ hz
    obtain ⟨v,w,hv,hw,rfl⟩ := h.prod_iff.mp ht
    exact h.op_mem.mpr ⟨hy,h.op_mem.mpr ⟨hv,((ec _).mp hw).1⟩⟩
  obtain ⟨F,fF,ok⟩ := h.markov_choose db W Q
    (by unfold Q Cross Injects IsFun; zf_form) ex
  refine ⟨F,fF,?_⟩
  intro x g xg
  obtain ⟨C,H,ec,cross,ig⟩ := ok _ _ xg
  have e : H = h.prod L C := h.ext fun z => (cross z).trans h.prod_iff.symm
  exact ⟨C,ec,e ▸ ig⟩

/-- Keep x in the output pair. The fiber injection first turns y into
a word v and an element w of the fiber at x. Concatenate v with the
initial word, then invoke the price certificate on (x,w). -/
private theorem markov_pack {words cert : V} (db : h.DFin B) (dy : h.DFin Y)
    (typed : M.Sub R (h.prod X Y))
    (join : M.Injects words (h.prod (h.space k M.two) (h.space l M.two)) (h.space p M.two))
    (cap : M.Injects cert (h.prod (h.space p M.two) R) (h.prod X Y))
    (bad : ∀ x, M.E x B → ∀ C, (∀ y, M.E y C ↔ M.E y Y ∧ M.App R x y) →
      ¬ M.DPrice l C Y) :
    ∃ e, M.Injects e (h.prod (h.prod (h.space k M.two) B) Y) (h.prod X Y) := by
  obtain ⟨F,fF,fiber⟩ := h.markov_fibers db dy bad
  let Q := fun i j => ∃ a x y g v w b, i = M.op (M.op a x) y ∧
    M.App F x g ∧ M.App g y (M.op v w) ∧ M.App words (M.op a v) b ∧
    M.E (M.op x w) (h.prod X Y) ∧ M.App cert (M.op b (M.op x w)) j
  have tot (i) (hi : M.E i (h.prod (h.prod (h.space k M.two) B) Y)) :
      ∃ j, M.E j (h.prod X Y) ∧ Q i j ∧ ∀ t, M.E t (h.prod X Y) → Q i t → t = j := by
    obtain ⟨u,y,hu,hy,rfl⟩ := h.prod_iff.mp hi
    obtain ⟨a,x,ha,hx,rfl⟩ := h.prod_iff.mp hu
    obtain ⟨g,_,xg,ug⟩ := fF.2 _ hx
    obtain ⟨C,ec,ig⟩ := fiber _ _ xg
    obtain ⟨r,hr,yr,ur⟩ := ig.1.2 _ hy
    obtain ⟨v,w,hv,hw,rfl⟩ := h.prod_iff.mp hr
    obtain ⟨b,hb,ab,ub⟩ := join.1.2 _ (h.op_mem.mpr ⟨ha,hv⟩)
    have xw := ((ec _).mp hw).2
    obtain ⟨j,hj,bj,uj⟩ := cap.1.2 _ (h.op_mem.mpr ⟨hb,xw⟩)
    refine ⟨j,hj,⟨a,x,y,g,v,w,b,rfl,xg,yr,ab,typed _ xw,bj⟩,?_⟩
    rintro t _ ⟨a',x',y',g',v',w',b',e,xg',yr',ab',_,bt⟩
    obtain ⟨e',rfl⟩ := h.op_inj.mp e
    obtain ⟨rfl,rfl⟩ := h.op_inj.mp e'
    obtain rfl := ug _ xg'
    obtain ⟨rfl,rfl⟩ := h.op_inj.mp (ur _ yr')
    obtain rfl := ub _ ab'
    exact uj _ bt
  obtain ⟨e,fe,ee⟩ := h.function _ _ Q (by unfold Q; zf_form) tot
  refine ⟨e,fe,?_⟩
  intro i i' j ij ij'
  obtain ⟨a,x,y,g,v,w,b,rfl,xg,yr,ab,_,bj⟩ := ((ee _ _).mp ij).2.2
  obtain ⟨a',x',y',g',v',w',b',rfl,xg',yr',ab',_,bj'⟩ := ((ee _ _).mp ij').2.2
  obtain ⟨rfl,tx⟩ := h.op_inj.mp (cap.2 _ _ _ bj bj')
  obtain ⟨rfl,rfl⟩ := h.op_inj.mp tx
  obtain ⟨rfl,rfl⟩ := h.op_inj.mp (join.2 _ _ _ ab ab')
  obtain rfl := h.app_unique fF xg xg'
  obtain ⟨_,_,ig⟩ := fiber _ _ xg
  obtain rfl := ig.2 _ _ _ yr yr'
  rfl

/-- The bad rows have price k whenever the whole bank has price k+l
and each bad row fails the price-l test. -/
theorem match_markov (dx : h.DFin X) (dy : h.DFin Y)
    (hk : M.E k M.N) (hl : M.E l M.N) (sum : M.AddTrace k l p)
    (sub : M.Sub B X) (typed : M.Sub R (h.prod X Y)) (cap : M.DPrice p R (h.prod X Y))
    (bad : ∀ x, M.E x B → ∀ C, (∀ y, M.E y C ↔ M.E y Y ∧ M.App R x y) →
      ¬ M.DPrice l C Y) (ne : ∃ t, M.E t Y) : M.DPrice k B X := by
  obtain ⟨_,join⟩ := h.match_words hk hl sum
  obtain ⟨_,price⟩ := h.dprice_iff.mp cap
  obtain ⟨_,pack⟩ := h.markov_pack (h.df_sub dx sub) dy typed join price bad
  exact h.dprice_iff.mpr (h.dyadic_cancel dx dy ne pack)

end IU872.ZF.Ops.Model
