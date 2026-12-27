import CountMain

namespace InvariantsUniversality.CountArity.Dock
open Set Function Relation
open scoped Classical
noncomputable section

abbrev Hat := {s : Set Cantor // s.Countable}
abbrev Names := {r : Row // (read r).Infinite}
def x (b : Names) : X := ⟨read b.val, read_countable _, b.property⟩
def allRows (b : Row) : Hat := ⟨read b, read_countable _⟩
def up (s : X) : Hat := ⟨s.val, s.property.1⟩
theorem up_inj : Injective up := fun _ _ h => Subtype.ext (congrArg (fun s : Hat => s.val) h)

theorem two : ∃ s t : X, s ≠ t := by
  refine ⟨⟨pool 0,pool_countable _,pool_infinite _⟩,⟨pool 1,pool_countable _,pool_infinite _⟩,?_⟩
  intro h
  obtain ⟨z,hz⟩ := (pool_infinite 0).nonempty
  exact disjoint_left.mp (pool_disjoint (show 0 ≠ 1 by decide)) hz
    ((show pool 0 = pool 1 from congrArg Subtype.val h) ▸ hz)

def ListLift (h : X → Hat) := ∃ g : Names → Row, Measurable g ∧ ∀ b, allRows (g b) = h (x b)
def Subcopy (e : Hat → X) := Injective e ∧
  ∃ g : Row → Names, Measurable g ∧ ∀ b, x (g b) = e (allRows b)
def Flat {A D : Type} (f : D → A) := ∀ s t, f s = f t

def Blocks (h : Hat → Hat) := ∃ P : Set Cantor → Set Cantor,
  (∀ S w, w ∈ (h S).val ↔ ∃ F, F.Finite ∧ F ⊆ S.val ∧ w ∈ P F) ∧
  (∀ F G, F.Finite → G.Finite → F ≠ G → Disjoint (P F) (P G)) ∧
  (¬Flat h → ∀ F, F.Finite → (P F).Infinite)

def Unary := ∀ (J : Type) [Countable J] (h : J → X → Hat), (∀ j, ListLift (h j)) →
  ∃ e, Subcopy e ∧ ∀ j, Blocks (h j ∘ e)

theorem reflects {h : Hat → Hat} (b : Blocks h) (v : ¬Flat h) (s t : Hat) :
    (h s).val ⊆ (h t).val ↔ s.val ⊆ t.val := by
  obtain ⟨P,mem,disj,big⟩ := b
  constructor
  · intro sub r hr
    obtain ⟨w,hw⟩ := (big v {r} (finite_singleton r)).nonempty
    have hs := (mem s w).mpr ⟨{r},finite_singleton r,singleton_subset_iff.mpr hr,hw⟩
    obtain ⟨F,hF,ht,hp⟩ := (mem t w).mp (sub hs)
    have eq : {r} = F := by
      by_contra ne
      exact disjoint_left.mp (disj _ _ (finite_singleton r) hF ne) hw hp
    exact ht (eq ▸ mem_singleton r)
  · intro st w hw
    obtain ⟨F,hF,hsub,hp⟩ := (mem s w).mp hw
    exact (mem t w).mpr ⟨F,hF,hsub.trans st,hp⟩

variable {I N Y B : Type} [MeasurableSpace B]

def Copy (q : B → Y) (c : X → Y) := Injective c ∧
  ∃ g : Names → B, Measurable g ∧ ∀ b, q (g b) = c (x b)

theorem refineCopy {q : B → Y} {c : X → Y} {e : Hat → X} (hc : Copy q c)
    (he : Subcopy e) : Copy q (c ∘ e ∘ up) := by
  obtain ⟨ic,f,mf,hf⟩ := hc
  obtain ⟨ie,g,mg,hg⟩ := he
  refine ⟨ic.comp (ie.comp up_inj),f ∘ g ∘ Subtype.val,
    mf.comp (mg.comp measurable_subtype_coe),fun b => ?_⟩
  exact (hf _).trans (congrArg c (hg b.val))

def Reduction (q : B → Y) (g : Names → B) := Measurable g ∧
  ∀ a b, q (g a) = q (g b) ↔ read a.val = read b.val

theorem x_onto : Surjective x := by
  intro s
  obtain ⟨r,e⟩ := exists_read s.property.1
  exact ⟨⟨r,e.symm ▸ s.property.2⟩,Subtype.ext e⟩

theorem fromReduction {q : B → Y} {g : Names → B} (r : Reduction q g) :
    ∃ c, Copy q c ∧ range c = range (q ∘ g) := by
  choose j hj using x_onto
  let c := q ∘ g ∘ j
  have h (a : Names) : q (g a) = c (x a) :=
    (r.2 _ _).mpr (congrArg (fun s : X => s.val) (hj (x a)).symm)
  refine ⟨c,⟨?_,g,r.1,h⟩,?_⟩
  · intro s t eq
    exact (hj s).symm.trans ((show x (j s) = x (j t) from
      Subtype.ext ((r.2 _ _).mp eq)).trans (hj t))
  · ext y
    constructor
    · rintro ⟨s,rfl⟩
      exact ⟨j s,rfl⟩
    · rintro ⟨a,rfl⟩
      exact ⟨x a,(h a).symm⟩

def Thin (f : I → X → N) := ∃ e, Subcopy e ∧
  ∀ i, Flat (f i ∘ e ∘ up) ∨ Injective (f i ∘ e ∘ up)

theorem listThin [Countable I] (one : Unary) (f : I → X → N)
    (h : I → X → Hat) (lift : ∀ i, ListLift (h i))
    (key : ∀ i s t, h i s = h i t ↔ f i s = f i t) : Thin f := by
  obtain ⟨e,he,blocks⟩ := one I h lift
  refine ⟨e,he,fun i => ?_⟩
  by_cases v : Flat (h i ∘ e)
  · exact Or.inl fun s t => (key i _ _).mp (v (up s) (up t))
  right
  intro s t eq
  have a := (key i _ _).mpr eq
  have p := congrArg Subtype.val a
  exact Subtype.ext (Subset.antisymm ((reflects (blocks i) v (up s) (up t)).mp p.subset)
    ((reflects (blocks i) v (up t) (up s)).mp p.symm.subset))

def Flags := ∀ (J : Type) [Countable J] (p : J → X → X → Prop),
  (∀ i, MeasurableSet {b : Names × Names | p i (x b.1) (x b.2)}) →
  ∃ e, Subcopy e ∧ ∀ i (s t u v : Hat), s ≠ t → u ≠ v →
    (s.val ⊆ t.val ↔ u.val ⊆ v.val) → (t.val ⊆ s.val ↔ v.val ⊆ u.val) →
    (p i (e s) (e t) ↔ p i (e u) (e v))

theorem flagThin [Countable I] (flags : Flags) (f : I → X → N)
    (test : ∀ i, MeasurableSet {b : Names × Names | f i (x b.1) = f i (x b.2)}) :
    Thin f := by
  obtain ⟨e,he,eq⟩ := flags I (fun i s t => f i s = f i t) test
  refine ⟨e,he,fun i => ?_⟩
  let z : Hat := ⟨∅,countable_empty⟩
  have hit (a b : Hat) (sub : a.val ⊆ b.val) (no : ¬b.val ⊆ a.val)
      (same : f i (e a) = f i (e b)) : Flat (f i ∘ e ∘ up) := by
    have anchor (s : X) : f i (e z) = f i (e (up s)) := by
      have nz : ¬(up s).val ⊆ z.val := fun h => s.property.2 (finite_empty.subset h)
      exact (eq i a b z (up s) (fun h => no (h ▸ Subset.rfl))
        (fun h => nz (h ▸ Subset.rfl)) (iff_of_true sub (empty_subset _))
        (iff_of_false no nz)).mp same
    exact fun s t => (anchor s).symm.trans (anchor t)
  by_cases k : Flat (f i ∘ e ∘ up)
  · exact Or.inl k
  right
  intro s t same
  by_contra ne
  by_cases st : s.val ⊆ t.val
  · exact k (hit (up s) (up t) st (fun ts => ne (Subtype.ext (Subset.antisymm st ts))) same)
  by_cases ts : t.val ⊆ s.val
  · exact k (hit (up t) (up s) ts st same.symm)
  obtain ⟨r,rs,rt⟩ := not_subset.mp st
  let a : Hat := ⟨{r},countable_singleton r⟩
  have small (u : X) : ¬u.val ⊆ a.val := fun h => u.property.2 ((finite_singleton r).subset h)
  have same' := (eq i (up s) (up t) a (up t) (fun h => ne (up_inj h))
    (fun h => small t (show (up t).val ⊆ a.val from (congrArg Subtype.val h.symm).subset))
    (iff_of_false st (fun h => rt (h (mem_singleton r)))) (iff_of_false ts (small t))).mp same
  exact k (hit a (up s) (singleton_subset_iff.mpr rs) (small s) (same'.trans same.symm))

def tree (m : N → Set N) (r : N) := {z | ReflTransGen (fun a b => b ∈ m a) r z}

variable [LinearOrder I]
structure HC (Y N I : Type) [LinearOrder I] where
  root : Y → N
  complete : Injective root
  child : N → Set N
  ext : Injective child
  rank : N → I
  ranks : ∀ z i, rank z ≤ i ↔ ∀ a ∈ child z, rank a < i
  small : ∀ y, (tree child (root y)).Countable

namespace HC
variable (H : HC Y N I)
def L (i : I) (y : Y) := {z | z ∈ tree H.child (H.root y) ∧ H.rank z = i}
def first (i : I) (y z : Y) := H.L i y ≠ H.L i z ∧ ∀ j < i, H.L j y = H.L j z
def edge (y z : Y) := y ≠ z ∧ ∃ i, H.first i y z ∧ (H.L i y ⊆ H.L i z ∨ H.L i z ⊆ H.L i y)

theorem separated {y z : Y} (a : ∀ i, H.L i y = H.L i z) : y = z := by
  have descend {u v : N} (p : v ∈ tree H.child u) : v = u ∨ H.rank v < H.rank u := by
    change ReflTransGen (fun a b => b ∈ H.child a) u v at p
    induction p with
    | refl => exact Or.inl rfl
    | @tail b c _ step ih =>
      have h := (H.ranks b _).mp le_rfl c step
      exact Or.inr (h.trans_le (ih.elim (fun e => le_of_eq (congrArg H.rank e)) le_of_lt))
  have get (u v : Y) (h : ∀ i, H.L i u = H.L i v) : H.root u ∈ tree H.child (H.root v) := by
    have p : H.root u ∈ H.L (H.rank (H.root u)) u := ⟨.refl,rfl⟩
    exact (show H.root u ∈ H.L (H.rank (H.root u)) v from h _ ▸ p).1
  apply H.complete
  rcases descend (get y z a) with e|lt
  · exact e
  exact (descend (get z y (fun i => (a i).symm))).elim Eq.symm (fun l => (lt_asymm lt l).elim)

def subTests (q : B → Y) := ∀ i, MeasurableSet {p : B × B | H.L i (q p.1) ⊆ H.L i (q p.2)}

theorem eqTest {q : B → Y} (s : H.subTests q) (i : I) :
    MeasurableSet {p : B × B | H.L i (q p.1) = H.L i (q p.2)} := by
  apply ((s i).inter ((s i).preimage measurable_swap)).congr
  exact Set.ext fun _ => Set.Subset.antisymm_iff.symm


theorem tests [Countable I] {q : B → Y} (s : H.subTests q) :
    MeasurableSet {p : B × B | q p.1 = q p.2} ∧
    MeasurableSet {p : B × B | H.edge (q p.1) (q p.2)} := by
  have eq : MeasurableSet {p : B × B | q p.1 = q p.2} := by
    apply (MeasurableSet.iInter (H.eqTest s)).congr
    ext p
    simp only [mem_iInter,mem_ofPred_eq]
    exact ⟨fun h => H.separated h,fun h i => congrArg (H.L i) h⟩
  refine ⟨eq,?_⟩
  unfold edge
  apply MeasurableSet.inter eq.compl
  change MeasurableSet {p : B × B | ∃ i, H.first i (q p.1) (q p.2) ∧ (H.L i (q p.1) ⊆ H.L i (q p.2) ∨ H.L i (q p.2) ⊆ H.L i (q p.1))}
  rw [ofPred_exists]
  refine MeasurableSet.iUnion fun i => ?_
  have prev : MeasurableSet {p : B × B | ∀ j < i, H.L j (q p.1) = H.L j (q p.2)} := by
    rw [ofPred_forall]
    exact MeasurableSet.iInter fun j => (MeasurableSet.const (j < i)).imp (H.eqTest s j)
  exact ((H.eqTest s i).compl.inter prev).inter ((s i).union ((s i).preimage measurable_swap))

def code {A : Set N} (num : A ↪ ℕ) (z : N) : Cantor :=
  fun k => decide (∃ a : A, num a = k ∧ a.val ∈ H.child z)

def fits (i : I) (y : Y) (A : Set N) := ∀ z ∈ H.L i y, H.child z ⊆ A

def Reader (q : B → Y) := ∀ i (A : Set N) (num : A ↪ ℕ),
  ∃ g : B → Row, Measurable g ∧ ∀ b, H.fits i (q b) A →
    read (g b) = H.code num '' H.L i (q b)

theorem faithful {A : Set N} (num : A ↪ ℕ) :
    InjOn (H.code num) {z | H.child z ⊆ A} := by
  have mono (z w : N) (hz : H.child z ⊆ A) (e : H.code num z = H.code num w) :
      H.child z ⊆ H.child w := by
    intro t ht
    let a : A := ⟨t,hz ht⟩
    have yes : H.code num z (num a) = true := decide_eq_true ⟨a,rfl,ht⟩
    rw [e,code,decide_eq_true_iff] at yes
    obtain ⟨b,hb,mem⟩ := yes
    rw [num.injective hb] at mem
    exact mem
  exact fun z hz w hw e => H.ext (Subset.antisymm (mono z w hz e) (mono w z hw e.symm))

variable {q : B → Y} {d : X → Y}

theorem select (wf : WellFounded ((· < ·) : I → I → Prop)) (reader : H.Reader q)
    (c : Copy q d) (alt : ∀ i, Flat (H.L i ∘ d) ∨ Injective (H.L i ∘ d)) :
    ∃ i h, ListLift h ∧ Injective h ∧
      (∀ s t, s ≠ t → H.first i (d s) (d t)) ∧
      (∀ s t, (h s).val ⊆ (h t).val ↔ H.L i (d s) ⊆ H.L i (d t)) := by
  obtain ⟨s,t,ne⟩ := two
  let good := {i | Injective (H.L i ∘ d)}
  have ex : good.Nonempty := by
    by_contra no
    exact ne (c.1 (H.separated fun i =>
      (alt i).elim (fun a => a s t) (fun a => (no ⟨i,a⟩).elim)))
  obtain ⟨i,hi,minimal⟩ := wf.has_min good ex
  have prior (j : I) (lt : j < i) : Flat (H.L j ∘ d) :=
    (alt j).resolve_right fun a => minimal j a lt
  let A := {z | ∃ j < i, z ∈ H.L j (d s)}
  have ca : A.Countable := (H.small (d s)).mono (by rintro z ⟨_,_,p,_⟩; exact p)
  have fitsAll (u : X) : H.fits i (d u) A := by
    rintro z ⟨path,rank⟩ w hw
    refine ⟨H.rank w,(H.ranks z i).mp rank.le w hw,?_⟩
    rw [← show H.L (H.rank w) (d u) = H.L (H.rank w) (d s) from
      prior _ ((H.ranks z i).mp rank.le w hw) u s]
    exact ⟨ReflTransGen.tail path hw,rfl⟩
  let := ca.toEncodable
  let num : A ↪ ℕ := ⟨Encodable.encode,Encodable.encode_injective⟩
  let h (u : X) : Hat := ⟨H.code num '' H.L i (d u),
    ((H.small (d u)).mono (fun _ p => p.1)).image _⟩
  have sub (u v : X) : (h u).val ⊆ (h v).val ↔ H.L i (d u) ⊆ H.L i (d v) :=
    (H.faithful num).image_subset_image_iff (fun z hz => fitsAll u z hz) (fun z hz => fitsAll v z hz)
  refine ⟨i,h,?_,?_,fun u v e => ⟨fun a => e (hi a),fun j l => prior j l u v⟩,sub⟩
  · obtain ⟨g,mg,eg⟩ := reader i A num
    obtain ⟨f,mf,ef⟩ := c.2
    refine ⟨g ∘ f,mg.comp mf,fun b => Subtype.ext ?_⟩
    have ok : H.fits i (q (f b)) A := (ef b).symm ▸ fitsAll _
    exact (eg _ ok).trans (congrArg (fun y => H.code num '' H.L i y) (ef b))
  · intro u v e
    have p : (h u).val = (h v).val := congrArg Subtype.val e
    exact hi (Subset.antisymm ((sub u v).mp p.subset) ((sub v u).mp p.symm.subset))

theorem atFirst {i : I} {y z : Y} (a : H.first i y z) :
    H.edge y z ↔ H.L i y ⊆ H.L i z ∨ H.L i z ⊆ H.L i y := by
  constructor
  · rintro ⟨_,j,b,p⟩
    rcases lt_trichotomy i j with l|e|l
    · exact (a.1 (b.2 _ l)).elim
    · exact e.symm ▸ p
    · exact (b.1 (a.2 _ l)).elim
  · exact fun p => ⟨fun e => a.1 (congrArg _ e),i,a,p⟩

def Inside (q : B → Y) (c : X → Y) := ∃ f, Copy q f ∧ range f ⊆ range c ∧
  ∀ s t : X, H.edge (f s) (f t) ↔ Comp s.val t.val

theorem bridge (wf : WellFounded ((· < ·) : I → I → Prop)) (reader : H.Reader q)
    (one : Unary) (c : Copy q d) (thin : Thin (fun i => H.L i ∘ d)) : H.Inside q d := by
  obtain ⟨a,ha,alt⟩ := thin
  obtain ⟨i,h,lh,ih,firsts,sub⟩ := H.select wf reader (refineCopy c ha) alt
  obtain ⟨b,hb,support⟩ := one Unit (fun _ => h) (fun _ => lh)
  have varies : ¬Flat (h ∘ b) := by
    obtain ⟨s,t,ne⟩ := two
    exact fun k => ne (up_inj (hb.1 (ih (k (up s) (up t)))))
  refine ⟨_,refineCopy (refineCopy c ha) hb,?_,?_⟩
  · rintro _ ⟨s,rfl⟩
    exact ⟨_,rfl⟩
  · intro s t
    by_cases eq : s = t
    · subst t
      exact iff_of_false (fun p => p.1 rfl) (comp_irrefl _)
    have fst := firsts _ _ (fun e => eq (up_inj (hb.1 e)))
    refine (H.atFirst fst).trans ?_
    have cmp (u v : X) :
        H.L i ((d ∘ a ∘ up) (b (up u))) ⊆ H.L i ((d ∘ a ∘ up) (b (up v))) ↔
        u.val ⊆ v.val :=
      (sub _ _).symm.trans (reflects (support ()) varies (up u) (up v))
    exact (or_congr (cmp s t) (cmp t s)).trans
      (and_iff_right (show s.val ≠ t.val from fun e => eq (Subtype.ext e))).symm

variable [Countable I]

def Every (q : B → Y) :=
  Measurable (fun b : ℕ → B => color H.edge (range (q ∘ b))) ∧
  ∀ c, Copy q c → H.Inside q c ∧ FullOn (color H.edge) (range c)

theorem finish (wf : WellFounded ((· < ·) : I → I → Prop)) (reader : H.Reader q)
    (s : H.subTests q) (one : Unary)
    (thin : ∀ c, Copy q c → Thin (fun i => H.L i ∘ c)) : H.Every q := by
  obtain ⟨eq,adj⟩ := H.tests s
  obtain ⟨meas,go⟩ := transfer q eq adj
  refine ⟨meas,fun c hc => ?_⟩
  have inside := H.bridge wf reader one hc (thin c hc)
  refine ⟨inside,go _ ?_⟩
  obtain ⟨f,hf,sub,edges⟩ := inside
  exact ⟨f,hf.1,sub,edges⟩

theorem everyCopy (wf : WellFounded ((· < ·) : I → I → Prop)) (reader : H.Reader q)
    (s : H.subTests q) (one : Unary) (flags : Flags) : H.Every q := by
  apply H.finish wf reader s one
  intro c hc
  apply flagThin flags
  intro i
  obtain ⟨g,mg,hg⟩ := hc.2
  apply ((H.eqTest s i).preimage (mg.prodMap mg)).congr
  ext p
  simp only [mem_preimage,mem_ofPred_eq,Prod.map_fst,Prod.map_snd,hg,comp_apply]

theorem everyLists (wf : WellFounded ((· < ·) : I → I → Prop)) (reader : H.Reader q)
    (s : H.subTests q) (one : Unary)
    (keys : ∀ c, Copy q c → ∃ h : I → X → Hat, (∀ i, ListLift (h i)) ∧
      ∀ i u v, h i u = h i v ↔ H.L i (c u) = H.L i (c v)) : H.Every q := by
  apply H.finish wf reader s one
  intro c hc
  obtain ⟨h,lift,key⟩ := keys c hc
  exact listThin one _ h lift key

omit [Countable I] in
theorem original (result : H.Every q) :
    Measurable (fun b : ℕ → B => color H.edge (range (q ∘ b))) ∧
    ∀ g, Reduction q g → FullOn (color H.edge) (range (q ∘ g)) ∧
      ∃ f, Reduction q f ∧ range (q ∘ f) ⊆ range (q ∘ g) ∧
        ∀ a b, H.edge (q (f a)) (q (f b)) ↔ Comp (read a.val) (read b.val) := by
  obtain ⟨meas,all⟩ := result
  refine ⟨meas,fun g r => ?_⟩
  obtain ⟨c,hc,eq⟩ := fromReduction r
  rw [← eq]
  obtain ⟨⟨d,⟨inj,f,mf,hf⟩,sub,edges⟩,full⟩ := all c hc
  refine ⟨full,f,⟨mf,fun a b => ?_⟩,?_,fun a b => ?_⟩
  · rw [hf,hf,inj.eq_iff]
    exact Subtype.ext_iff
  · rintro _ ⟨a,rfl⟩
    exact sub ⟨x a,(hf a).symm⟩
  · rw [hf,hf]
    exact edges (x a) (x b)

omit [Countable I] in
theorem post {Z : Type} (h : H.Every q) (π : Cantor → Z) (sur : Surjective π)
    (c : X → Y) (hc : Copy q c) (z : Z) :
    ∃ S ⊆ range c, S.Countable ∧ S.Infinite ∧ π (color H.edge S) = z :=
  onto_image (h.2 c hc).2 sur z

end HC
end
end InvariantsUniversality.CountArity.Dock
