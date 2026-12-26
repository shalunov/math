import ICNat

namespace IU842
universe u
variable {V : Type u} [S : L.Structure V] {z w a b c d x y : V}

variable {C Y m A B P R f : V}

/-- The closure conditions apply to sequences that are sets in the model. -/
structure Field (w X : V) (D : V → Prop) : Prop where
  inside : ∀ a, D a → sub a X
  full : D X
  compl : ∀ a, D a → ∃ b, D b ∧ ∀ t, e t b ↔ e t X ∧ ¬e t a
  unions : ∀ f, fn f (N w) D → ∃ a, D a ∧ unionSeq w f a

def difference (b a c : V) := ∀ t, e t c ↔ e t b ∧ ¬ e t a

theorem fn.toRange {X D E : V → Prop} (hf : fn f X D) (h : ∀ b, D b → E b) :
    fn f X E := by
  refine ⟨?_,hf.2⟩
  intro p hp
  obtain ⟨x,y,hx,hy,o⟩ := hf.1 p hp
  exact ⟨x,y,hx,h _ hy,o⟩

namespace ZF
variable (h : ZF z w)
include h

theorem seqUnionUnique {b : V} (p : unionSeq w f a) (q : unionSeq w f b) : a = b :=
  h.ext fun t => (p t).trans (q t).symm

theorem unionBound {X : V} {D : V → Prop} (hf : fn f (N w) D)
    (b : ∀ x, D x → sub x X) : ∃ a, sub a X ∧ unionSeq w f a := by
  have : Nonempty V := ⟨z⟩
  obtain ⟨a,ha⟩ := h.sep X (fun t => ∃ i u, N w i ∧ G f i u ∧ e t u) (by fm)
  refine ⟨a,fun t ht => ((ha _).mp ht).1,fun t => (ha _).trans (and_iff_right_of_imp ?_)⟩
  rintro ⟨i,u,_,gu,tu⟩
  exact b _ (hf.typed gu).2 _ tu

theorem fullField (X : V) : Field w X (allY X) := by
  have : Nonempty V := ⟨z⟩
  refine ⟨fun _ t => t,sub.refl X,?_,fun _ hf => h.unionBound hf fun _ t => t⟩
  intro a _
  obtain ⟨b,hb⟩ := h.sep X (fun t => ¬ e t a) (by fm)
  exact ⟨b,fun _ hu => ((hb _).mp hu).1,hb⟩

theorem openFull (C : V) : opens w C C :=
  ⟨sub.refl _,fun _ _ => ⟨z,h.zero,fun _ u _ => u⟩⟩

theorem borelField (C : V) : Field w C (bor w C) := by
  have : Nonempty V := ⟨z⟩
  refine ⟨fun _ t => t.1, ⟨sub.refl _,fun _ s => s.2.1 _ (h.openFull C)⟩,?_,?_⟩
  · intro a ba
    obtain ⟨b,sb,hb⟩ := (h.fullField C).compl a ba.1
    refine ⟨b,⟨sb,?_⟩,hb⟩
    intro u su
    obtain ⟨c,cu,hc⟩ := su.2.2.1 a (ba.2 _ su)
    exact h.ext (x:=c) (y:=b) (fun t => (hc t).trans (hb t).symm) ▸ cu
  · intro f hf
    obtain ⟨b,sb,hb⟩ := h.unionBound hf (X:=C) (fun _ t => t.1)
    refine ⟨b,⟨sb,?_⟩,hb⟩
    intro u su
    obtain ⟨c,cu,hc⟩ := su.2.2.2 f (hf.toRange (fun _ t => t.2 _ su))
    exact h.seqUnionUnique hc hb ▸ cu

theorem borelSet (C : V) :
    ∃ B, (∀ a, e a B ↔ bor w C a) ∧ sigma w C B ∧
      ∀ T, sigma w C T → sub B T := by
  have : Nonempty V := ⟨z⟩
  obtain ⟨p,hp⟩ := h.pow C
  obtain ⟨B,b⟩ := h.sep p (bor w C) (by fm)
  have spec (x : V) : e x B ↔ bor w C x :=
    (b x).trans (and_iff_right_of_imp fun t => (hp x).mpr t.1)
  have bo := h.borelField C
  refine ⟨B,spec,⟨fun x hx => ((spec x).mp hx).1,fun x hx =>
    (spec _).mpr ⟨hx.1,fun _ s => s.2.1 x hx⟩,?_,?_⟩,fun t ht a ha => ((spec _).mp ha).2 t ht⟩
  · intro x hx
    obtain ⟨y,by',cy⟩ := bo.compl x ((spec x).mp hx)
    exact ⟨y,(spec y).mpr by',cy⟩
  · intro f hf
    obtain ⟨x,hx,uf⟩ := bo.unions f (hf.toRange fun _ t => (spec _).mp t)
    exact ⟨x,(spec x).mpr hx,uf⟩

variable {X U : V} {D : V → Prop}

theorem fieldUnion (F : Field w X D) (ha : D a) (hb : D b) :
    ∃ c, D c ∧ ∀ t, e t c ↔ e t a ∨ e t b := by
  have : Nonempty V := ⟨z⟩
  obtain ⟨p,hp⟩ := h.pair a b
  obtain ⟨g,hg,r⟩ := h.graph w p
    (fun i y => (i = z ∧ y = a) ∨ (i ≠ z ∧ y = b)) (by fm) (by
      intro i _
      by_cases hz : i = z
      · exact ⟨a,⟨(hp _).mpr (.inl rfl),.inl ⟨hz,rfl⟩⟩,
          fun _ u => (u.2.resolve_right fun t => t.1 hz).2⟩
      · exact ⟨b,⟨(hp _).mpr (.inr rfl),.inr ⟨hz,rfl⟩⟩,
          fun _ u => (u.2.resolve_left fun t => hz t.1).2⟩)
  obtain ⟨c,hc,uc⟩ := F.unions g (hg.toRange fun y hy =>
    ((hp y).mp hy).elim (fun e' => e'.symm ▸ ha) (fun e' => e'.symm ▸ hb))
  refine ⟨c,hc,fun t => (uc t).trans ?_⟩
  constructor
  · rintro ⟨i,y,_,iy,ty⟩
    rcases (hp _).mp (hg.typed iy).2 with rfl|rfl
    · exact .inl ty
    · exact .inr ty
  · rintro (ta|tb)
    · exact ⟨z,a,h.zero,(r _ _).mpr ⟨h.zero,(hp _).mpr (.inl rfl),.inl ⟨rfl,rfl⟩⟩,ta⟩
    · obtain ⟨j,nj,s⟩ := h.next h.zero
      have ne := h.neZero ((s _).mpr (.inr rfl))
      exact ⟨j,b,nj,(r _ _).mpr ⟨nj,(hp _).mpr (.inr rfl),.inr ⟨ne,rfl⟩⟩,tb⟩

theorem fieldDiff (F : Field w X D) (ha : D a) (hb : D b) :
    ∃ c, D c ∧ difference a b c := by
  obtain ⟨u,du,hu⟩ := F.compl a ha
  obtain ⟨v,dv,hv⟩ := h.fieldUnion F du hb
  obtain ⟨c,dc,hc⟩ := F.compl v dv
  refine ⟨c,dc,fun t => ?_⟩
  have m := F.inside _ ha t
  rw [hc,hv,hu]
  tauto

theorem compactBorel (k : compact w C a) : bor w C a := by
  obtain ⟨sa,b,ob,hb⟩ := k
  refine ⟨sa,fun B s => ?_⟩
  obtain ⟨v,ev,hv⟩ := s.2.2.1 b (s.2.1 _ ob)
  have va : v = a := by
    apply h.ext
    intro t
    have m := sa t
    rw [hv,hb]
    tauto
  exact va ▸ ev

theorem addIncl (p : plus z w x y a) (hx : cut z w x) (hy : cut z w y) :
    sub x a ∧ sub y a := by
  constructor
  · intro t tt
    obtain ⟨i,j,ni,nj,o⟩ := hx.1 t tt
    obtain ⟨s,hs,os⟩ := (p.2 _ _ ⟨ni,nj⟩).mpr (.inl ⟨t,tt,o⟩)
    exact h.opSingle os o ▸ hs
  · intro t tt
    obtain ⟨i,j,ni,nj,o⟩ := hy.1 t tt
    obtain ⟨s,hs,os⟩ := (p.2 _ _ ⟨ni,nj⟩).mpr (.inr (.inl ⟨t,tt,o⟩))
    exact h.opSingle os o ▸ hs

theorem lawMono (F : Field w X D) (lm : law z w D m)
    (ma : G m a x) (mb : G m b y) (ab : sub a b) : sub x y := by
  obtain ⟨da,cx⟩ := lm.1.typed ma
  obtain ⟨db,_⟩ := lm.1.typed mb
  obtain ⟨c,dc,cv⟩ := h.fieldDiff F db da
  obtain ⟨r,mc⟩ := lm.1.val dc
  have p := lm.2.2.1 a c b x r y ma mc mb
    (fun t ta tc => ((cv _).mp tc).2 ta)
    (fun t => by have m' := ab t; rw [cv]; tauto)
  exact (h.addIncl p cx (lm.1.typed mc).2).1

theorem zeroMass_iff (F : Field w X D) (lm : law z w D m) :
    G m X z ↔ ∀ a, D a → G m a z := by
  refine ⟨fun mz a da => ?_,fun g => g X F.full⟩
  obtain ⟨r,mr⟩ := lm.1.val da
  have rz := h.lawMono F lm mr mz (F.inside _ da)
  have r0 := h.antisymm rz (fun i ii => (h.empty _ ii).elim)
  exact r0 ▸ mr

theorem positiveMass_iff (F : Field w X D) (lm : law z w D m) :
    (∃ r, G m X r ∧ sub z r ∧ r ≠ z) ↔ ¬ ∀ a, D a → G m a z := by
  rw [← h.zeroMass_iff F lm]
  constructor
  · rintro ⟨r,hr,_,ne⟩ mz
    exact ne (lm.1.unique hr mz F.full)
  · intro nz
    obtain ⟨r,hr⟩ := lm.1.val F.full
    exact ⟨r,hr,fun i ii => (h.empty _ ii).elim,fun eq => nz (eq ▸ hr)⟩

end ZF
end IU842
