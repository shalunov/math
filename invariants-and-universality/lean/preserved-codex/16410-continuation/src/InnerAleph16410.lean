import InnerNext16410
/-! The canonical enumeration works at every inner ordinal, without
a well-foundedness assumption and before establishing inner choice. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 5500000
noncomputable section
namespace IU16410.Construct
open ZFCModel Test
variable {M : ZFCModel.{0}} {i r c : Obj M}

theorem num_range (o : M.Ordinal i.val) (h : Num M (omegaL M) i c) (y : Obj M) :
    mem M y c ∧ Inf M (omegaL M) y → ∃ j, mem M j i ∧ Num M (omegaL M) j y := by
  obtain ⟨g,u,t⟩ := h
  intro p
  obtain ⟨j,m,z⟩ := (u.2 _).mp p
  obtain ⟨_,_,e,l⟩ := t _ m
  rw [e _ z]
  exact ⟨j,m,g,l,fun _ b => t _ (o.1 _ m _ b)⟩

theorem num_step (o : M.Ordinal i.val)
    (h : ∀ r, mem M r i → ∃! y, Num M (omegaL M) r y) :
    ∃! c, Num M (omegaL M) i c := by
  obtain ⟨f,e,_⟩ := graph_num _ _ h
  obtain ⟨c,b,t⟩ := least_above i f (fun x y _ p =>
    ((e x y).mp p).2.choose_spec.1.1.1.1)
  have prev {r y} (m : mem M r i) (a : Num M (omegaL M) r y) :
      Row M (omegaL M) f r y := by
    refine ⟨a.choose_spec.1.1,fun d => ?_⟩
    constructor
    · intro q
      obtain ⟨j,u,v⟩ := num_range (ord_mem o m) a d q
      exact ⟨j,u,(e j d).mpr ⟨o.1 _ m _ u,v⟩⟩
    rintro ⟨j,u,v⟩
    obtain ⟨z,l,g⟩ := restriction (ord_mem o m) a u
    obtain ⟨w,n⟩ := (e j d).mp v
    rw [(h j w).unique n g]
    exact ⟨l,g.choose_spec.1.1⟩
  have p : Num M (omegaL M) i c := by
    refine ⟨f,⟨b.1,fun d => ?_⟩,?_⟩
    · constructor
      · rintro ⟨m,u⟩
        by_contra n
        apply t d m
        refine ⟨u,fun r y a g => ?_⟩
        have q := prev a ((e r y).mp g).2
        rcases obj_compare (x := y) (y := d) q.1.1.1 u.1.1 with rfl|l|l
        · exact (n ⟨r,a,g⟩).elim
        · exact l
        obtain ⟨j,w,s⟩ := (q.2 _).mp ⟨l,u⟩
        exact (n ⟨j,o.1 _ a _ w,s⟩).elim
      rintro ⟨r,m,z⟩
      exact ⟨b.2 r d m z,((e _ _).mp z).2.choose_spec.1.1⟩
    intro r m
    obtain ⟨y,q,l⟩ := h _ m
    exact ⟨y,(e _ _).mpr ⟨m,q⟩,fun z v => l z ((e _ _).mp v).2,prev m q⟩
  exact ⟨c,p,fun _ q => num_uniq o h q p⟩

theorem num_exists (o : M.Ordinal i.val) : ∃! c, Num M (omegaL M) i c := by
  have d : Test M (fun s => ∃! c, Num M (s 1) (s 0) c) := by
    unfold ExistsUnique
    apply Test.some;apply Test.both;apply num_test;apply Test.every
    apply Test.imp;apply num_test;apply Test.eq
  obtain ⟨p,w⟩ := d
  apply num_step o
  exact obj_induct (fun r => ∃! c, Num M (omegaL M) r c) p
    (fun _ => omegaL M) (fun _ => w _) o (fun _ h => num_step (ord_mem o h))

theorem inner_inf (a b k c : Obj M) :
    (inner M a b k).InfiniteCard c ↔ Inf M (omegaL M) c :=
  and_congr (inner_card _ _ _ _) Iff.rfl

theorem inner_isAleph (o : M.Ordinal i.val) (h : Num M (omegaL M) i c) (a b k : Obj M) :
    (inner M a b k).IsAleph i c := by
  let V := inner M a b k
  obtain ⟨f,e,w⟩ := graph_num i (omegaL M) (fun _ m => num_exists (ord_mem o m))
  have val (r) (m : mem M r i) (y) (u : Num M (omegaL M) r y) :
      V.app f r=y := by
    apply inner_application a b k _ _ _ ((e _ _).mpr ⟨m,u⟩)
    exact fun z t => (num_exists (ord_mem o m)).unique ((e r z).mp t).2 u
  have ev (r : Obj M) (m : mem M r i) : Num M (omegaL M) r (V.app f r) := by
    obtain ⟨y,g,_⟩ := num_exists (ord_mem o m)
    rw [val r m y g]; exact g
  have less {x y} (r s : Obj M) (u : mem M r i) (l : mem M r s)
      (os : M.Ordinal s.val) (p : Num M (omegaL M) r x) (q : Num M (omegaL M) s y) :
      mem M x y := by
    obtain ⟨z,t,g⟩ := restriction os q l
    rw [(num_exists (ord_mem o u)).unique p g];exact t
  refine ⟨(inner_inf _ _ _ _).mpr h.choose_spec.1.1,f,⟨?_,?_⟩,?_,?_⟩
  · intro z v
    obtain ⟨r,y,m,p,d⟩ := w z v
    exact ⟨r,m,by change z=ordPair M r (V.app f r);rw [val r m _ p];exact d⟩
  · intro r u
    exact ⟨less r i u u o (ev r u) h,(e _ _).mpr ⟨u,ev r u⟩⟩
  · intro r s u l
    constructor
    · exact fun t => less r s u t (ord_mem o l) (ev _ u) (ev _ l)
    intro v
    rcases o.2.2 _ _ u l with t|t|t
    · have eq : r=s := Subtype.ext t
      rw [eq] at v;exact (not_self M _ v).elim
    · exact t
    have p := less s r l t (ord_mem o u) (ev _ l) (ev _ u)
    have q := (ev _ u).choose_spec.1.1.1.1
    exact (not_self M _ (q.1 _ p _ v)).elim
  intro d
  constructor
  · rintro ⟨u,q⟩
    obtain ⟨r,m,z⟩ := num_range o h d ⟨u,(inner_inf _ _ _ _).mp q⟩
    exact ⟨r,m,val _ m _ z⟩
  rintro ⟨r,m,rfl⟩
  exact ⟨less r i m m o (ev r m) h,(inner_inf _ _ _ _).mpr (ev r m).choose_spec.1.1⟩

/-- Only well-orderability remains for the original ZFC fields on L. -/
theorem inner_fixed_ordinals (M : ZFCModel.{0}) :
    ∃ a b k : Obj M, let V := inner M a b k
      V.Next V.omega a ∧ V.Next a b ∧ V.IsAleph a k ∧
      (V.ZFC ↔ ∀ X, ∃ i, V.Ordinal i ∧ V.Equinum X i) := by
  obtain ⟨a,b,t⟩ := inner_remaining M
  have o := (inner_ord a b a a).mp (t a).1.1.1
  obtain ⟨k,g,_⟩ := num_exists o
  have z := inner_isAleph o g a b k
  exact ⟨a,b,k,(t k).1,(t k).2.1,z,((t k).2.2).trans (and_iff_left z)⟩
end IU16410.Construct
