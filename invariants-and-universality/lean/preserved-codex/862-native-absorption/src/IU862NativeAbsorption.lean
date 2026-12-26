import IU882Leading
import IU882ConeLaw

/-! Internal binary-product and absorption maps on the arbitrary-model degree carrier. -/
open IU16410 IU823FO IU882 Classical
noncomputable section
namespace IU862.Native
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 1500000
set_option maxRecDepth 3000

def ProdObj (M : Model.{u}) (X Y : M.obj) :=
  collect M fun p => ∃ x y, M.mem x X ∧ M.mem y Y ∧ p = M.ordered x y

theorem prodObj_spec (X Y p : M.obj) :
    M.mem p (ProdObj M X Y) ↔ ∃ x y, M.mem x X ∧ M.mem y Y ∧ p = M.ordered x y := by
  apply collect_spec
  let B := M.power (M.power (M.sUnion (M.pair X Y)))
  obtain ⟨P,e⟩ := sep B (p:=fun p => ∃ x y, M.mem x X ∧ M.mem y Y ∧ p = M.ordered x y) (by iq)
  refine ⟨P,fun p => (e p).trans ⟨And.right,?_⟩⟩
  rintro ⟨x,y,hx,hy,rfl⟩
  exact ⟨pair_bound hx hy, x,y,hx,hy,rfl⟩

theorem pair_mem {X Y x y : M.obj} (hx : M.mem x X) (hy : M.mem y Y) :
    M.mem (M.ordered x y) (ProdObj M X Y) :=
  (prodObj_spec _ _ _).mpr ⟨_,_,hx,hy,rfl⟩

theorem first_mem {X Y p : M.obj} (h : M.mem p (ProdObj M X Y)) :
    M.mem (First M p) X := by
  obtain ⟨x,y,hx,_,rfl⟩ := (prodObj_spec _ _ _).mp h
  simpa only [first_ord] using hx

theorem second_mem {X Y p : M.obj} (h : M.mem p (ProdObj M X Y)) :
    M.mem (Second M p) Y := by
  obtain ⟨x,y,_,hy,rfl⟩ := (prodObj_spec _ _ _).mp h
  simpa only [second_ord] using hy

def ProductTest (M : Model.{u}) (U V A : M.obj) :=
  Big M U fun x => Big M V fun y => M.mem (M.ordered x y) A

/-- The outer quantifier is exactly U, not V. This tests every internal subset. -/
def TensorLaw (M : Model.{u}) (X Y U V T : M.obj) :=
  Ultra M (ProdObj M X Y) T ∧ ∀ A, M.sub A (ProdObj M X Y) →
    (M.mem A T ↔ ProductTest M U V A)

variable {X Y U W L T : M.obj}

theorem tensor_exists (u : Ultra M X U) (w : Ultra M Y W) :
    ∃ T, TensorLaw M X Y U W T := by
  apply makeUltra (ProdObj M X Y) (ProductTest M U W)
  · unfold ProductTest
    apply dBig
    apply dBig
    iq
  · exact u.all fun _ x => w.all fun _ y => pair_mem x y
  · intro t
    obtain ⟨_,_,e⟩ := u.witness t
    obtain ⟨_,_,k⟩ := w.witness e
    exact M.empty_spec _ k
  · intro A B S a b h
    exact u.combine a b fun _ _ k l => w.combine k l fun _ _ => h _
  · intro A
    let p := fun x y => M.mem (M.ordered x y) A
    rcases u.decide (p:=fun x => Big M W (p x))
      (by unfold p; apply dBig; iq) with k|k
    · exact .inl k
    · right
      apply u.mono k
      intro x hx nx
      apply w.mono ((w.decide (p:=p x) (by unfold p; iq)).resolve_left nx)
      exact fun y hy t => (diff_spec _ _ _).mpr ⟨pair_mem hx hy,t⟩

theorem tensor_big (u : Ultra M X U) (w : Ultra M Y W)
    (t : TensorLaw M X Y U W T) {p : M.obj → Prop} (d : D (base M) p) :
    Big M T p ↔ Big M U fun x => Big M W fun y => p (M.ordered x y) := by
  obtain ⟨A,h⟩ := sep (ProdObj M X Y) d
  have a : M.sub A (ProdObj M X Y) := fun z hz => ((h z).mp hz).1
  rw [big_congr t.1 (q:=fun z => M.mem z A) (fun z hz => by rw [h,and_iff_right hz]),
    t.1.big_iff a,t.2 _ a]
  exact big_congr u fun _ hx => big_congr w fun _ hy =>
    (h _).trans (and_iff_right (pair_mem hx hy))

theorem tensor_first (u : Ultra M X U) (w : Ultra M Y W)
    (t : TensorLaw M X Y U W T) : Projects M (ProdObj M X Y) T X U := by
  obtain ⟨f,m,e⟩ := realize (ProdObj M X Y) X (First M) (vFirst (V.root M))
    (fun _ => first_mem)
  refine ⟨f,m,fun A a => ?_⟩
  rw [← u.big_iff a,← t.1.big_iff (inv_sub _ _ _),
    tensor_big u w t (((V.root M).mem (V.const _)))]
  exact big_congr u fun x hx => ⟨fun xA => w.all fun y hy => by
    have hp := pair_mem hx hy
    rw [inv_spec,e _ hp,first_ord]
    exact ⟨hp,xA⟩,fun k => by
      obtain ⟨_,_,h⟩ := w.witness k
      have hp := ((inv_spec _ _ _ _).mp h).1
      rw [inv_spec,e _ hp,first_ord] at h
      exact h.2⟩

theorem tensor_second (u : Ultra M X U) (w : Ultra M Y W)
    (t : TensorLaw M X Y U W T) : Projects M (ProdObj M X Y) T Y W := by
  obtain ⟨f,m,e⟩ := realize (ProdObj M X Y) Y (Second M) (vSecond (V.root M))
    (fun _ => second_mem)
  refine ⟨f,m,fun A a => ?_⟩
  rw [← w.big_iff a,← t.1.big_iff (inv_sub _ _ _),
    tensor_big u w t (((V.root M).mem (V.const _)))]
  refine ⟨fun k => u.all fun x hx => w.mono k fun y hy yA => ?_,?_⟩
  · have hp := pair_mem hx hy
    rw [inv_spec,e _ hp,second_ord]
    exact ⟨hp,yA⟩
  · intro k
    obtain ⟨_,_,h⟩ := u.witness k
    exact w.mono h fun _ _ hy => by
      have hp := ((inv_spec _ _ _ _).mp hy).1
      rw [inv_spec,e _ hp,second_ord] at hy
      exact hy.2

def JoinDegree (M : Model.{u}) (d e : M.obj) :=
  pick M.empty fun q => ∃ r s : Real M, d = degree r ∧ e = degree s ∧ q = degree (join r s)

theorem join_degree_spec (r s : Real M) :
    JoinDegree M (degree r) (degree s) = degree (join r s) := by
  apply pick_spec
  · exact ⟨r,s,rfl,rfl,rfl⟩
  · rintro q ⟨x,y,h,k,rfl⟩
    obtain ⟨rx,xr⟩ := (degree_eq r x).mp h
    obtain ⟨sy,ys⟩ := (degree_eq s y).mp k
    exact (degree_eq _ _).mpr ⟨join_le (xr.trans (join_l r s)) (ys.trans (join_r r s)),
      join_le (rx.trans (join_l x y)) (sy.trans (join_r x y))⟩

theorem vJoinDegree {Γ : Type u} {A : Ctx M Γ} {d e : Γ → M.obj}
    (hd : V A d) (he : V A e) : V A (fun t => JoinDegree M (d t) (e t)) := by
  apply V.pick (r:=fun t q => ∃ r s : Real M, d t = degree r ∧ e t = degree s ∧ q = degree (join r s))
    (V.const M.empty)
  apply D.exR
  apply D.exR
  let x := RV.view (V.last A.up)
  let y := RV.view (V.last A.up.up)
  exact (hd.up.up.up.eq (V.degree x.up)).and
    ((he.up.up.up.eq (V.degree y)).and ((V.last A).up.up.eq (V.degree (x.up.join y))))

/-- The actual internal graph x ↦ (F(x),x∨F(x)); no choice of representatives. -/
theorem pair_graph {f : M.obj} (h : Maps M (Deg M) (Deg M) f) :
    ∃ g, Maps M (Deg M) (ProdObj M (Deg M) (Deg M)) g ∧
      ∀ d, M.mem d (Deg M) →
        read M g d = M.ordered (read M f d) (JoinDegree M d (read M f d)) := by
  let x := V.root M
  have y := (V.const f).rd x
  apply realize (Deg M) _ _ (y.ord (vJoinDegree x y))
  intro d hd
  have hy := h.2 d hd
  apply pair_mem hy
  obtain ⟨r,dr⟩ := (deg_spec _).mp hd
  obtain ⟨s,ds⟩ := (deg_spec _).mp hy
  rw [ds,dr,join_degree_spec]
  exact (deg_spec _).mpr ⟨_,rfl⟩


/-- Uniformity along actual model-real representatives: one fixed oracle b
works across a W-large set of degrees, in both directions of the cone test.
This is the local §8.2.2 consequence still needed from a representation. -/
def UniformSections (M : Model.{u}) (W L : M.obj) :=
  ∀ A, ∃ (b : Real M) (B : M.obj), M.mem B W ∧
    ∀ d, M.mem d B → ∀ r : Real M, degree r = d →
      ∀ y : Real M, TLe (join b r) y →
        (M.mem (M.ordered d (degree y)) A ↔
          Big M L fun e => M.mem (M.ordered d e) A)

theorem internal_forward_test {f g : M.obj}
    (u : Ultra M (Deg M) U) (l : Ultra M (Deg M) L) (m : Martin M L)
    (mf : Maps M (Deg M) (Deg M) f)
    (law : ∀ A, M.sub A (Deg M) → (M.mem A U ↔ M.mem (inv M (Deg M) f A) L))
    (e : ∀ d, M.mem d (Deg M) →
      read M g d = M.ordered (read M f d) (JoinDegree M d (read M f d)))
    (uniform : UniformSections M U L) {A : M.obj} (a : ProductTest M U L A) :
    Big M L fun x => M.mem (read M g x) A := by
  obtain ⟨b,B,hB,hb⟩ := uniform A
  have fbig := u.combine
    ((u.big_iff (u.sub hB)).mpr hB) a (r:=fun d =>
      M.mem d B ∧ Big M L (fun e => M.mem (M.ordered d e) A))
    (fun _ _ => And.intro)
  have ddef {Γ : Type u} {K : Ctx M Γ} {d : Γ → M.obj} (v : V K d) :
      D K (fun t => M.mem (d t) B ∧ Big M L (fun e => M.mem (M.ordered (d t) e) A)) :=
    (v.mem (V.const _)).and (dBig L ((v.up.ord (V.last K)).mem (V.const _)))
  have df := (V.const f).rd (V.root M)
  obtain ⟨c,hc⟩ := (cone_big l m (ddef df)).mp
    ((big_pull l u mf law (ddef (V.root M))).mp fbig)
  apply (cone_big l m (((V.const g).rd (V.root M)).mem (V.const _))).mpr
  refine ⟨join b c,fun x hx => ?_⟩
  have a₁ := hc x ((join_r b c).trans hx)
  have dx := (deg_spec _).mpr ⟨x,rfl⟩
  obtain ⟨r,hr⟩ := (deg_spec _).mp (mf.2 _ dx)
  have t : TLe (join b r) (join x r) :=
    join_le ((join_l b c).trans (hx.trans (join_l x r))) (join_r x r)
  have k := (hb _ a₁.1 r hr.symm (join x r) t).mpr a₁.2
  rw [e _ dx,hr,join_degree_spec]
  simpa only [hr] using k

/-- The printed absorption map really sends the internal cone law to the
specified outer-first product, assuming uniform sections for W. -/
theorem pair_projects {f : M.obj}
    (u : Ultra M (Deg M) U) (l : Ultra M (Deg M) L) (m : Martin M L)
    (mf : Maps M (Deg M) (Deg M) f)
    (law : ∀ A, M.sub A (Deg M) → (M.mem A U ↔ M.mem (inv M (Deg M) f A) L))
    (uniform : UniformSections M U L)
    (t : TensorLaw M (Deg M) (Deg M) U L T) :
    ∃ g, Maps M (Deg M) (ProdObj M (Deg M) (Deg M)) g ∧
      (∀ d, M.mem d (Deg M) →
        read M g d = M.ordered (read M f d) (JoinDegree M d (read M f d))) ∧
      ∀ A, M.sub A (ProdObj M (Deg M) (Deg M)) →
        (M.mem A T ↔ M.mem (inv M (Deg M) g A) L) := by
  obtain ⟨g,mg,e⟩ := pair_graph mf
  refine ⟨g,mg,e,?_⟩
  have forward (A : M.obj) (a : M.sub A (ProdObj M (Deg M) (Deg M))) (h : M.mem A T) :
      M.mem (inv M (Deg M) g A) L := by
    have c := internal_forward_test u l m mf law e uniform ((t.2 A a).mp h)
    apply (l.big_iff (inv_sub _ _ _)).mp
    exact l.mono c fun x hx h => (inv_spec _ _ _ _).mpr ⟨hx,h⟩
  refine fun A a => ⟨forward A a,fun hA => ?_⟩
  rcases t.1.2.2.2.2 A a with h|⟨B,hB,disj⟩
  · exact h
  · have p := forward B (t.1.sub hB) hB
    have q := l.combine ((l.big_iff (inv_sub _ _ _)).mpr hA)
      ((l.big_iff (inv_sub _ _ _)).mpr p) (r:=fun _ => False) (by
        intro x _ h₁ h₂
        exact disj _ ((inv_spec _ _ _ x).mp h₂).2 ((inv_spec _ _ _ x).mp h₁).2)
    obtain ⟨_,_,bad⟩ := l.witness q
    exact bad.elim


/-- The hypothesis concerns arbitrary internally definable, partially
defined single-valued enumerations indexed by the model's omega. -/
def AvoidsEnumerations (M : Model.{u}) (W : M.obj) :=
  ∀ P : N M → M.obj → Prop,
    (∀ {Γ : Type u} {A : Ctx M Γ} {i : Γ → N M} {x : Γ → M.obj},
      Num A i → V A x → D A (fun t => P (i t) (x t))) →
    (∀ i x y, P i x → P i y → x = y) →
    Big M W (fun x => ¬ ∃ i, P i x)

theorem enumeration_avoid_of_commutes (w : Ultra M Y W) (c : Commutes M W)
    (free : ∀ p, Big M W (fun x => x ≠ p)) : AvoidsEnumerations M W := by
  intro P d h
  exact avoids_enum w c free P d h

def LowerHits (M : Model.{u}) (g d y : M.obj) :=
  ∃ x, Below M x d ∧ Second M (read M g x) = y

theorem dLowerHits {Γ : Type u} {A : Ctx M Γ} {d y : Γ → M.obj}
    (g : M.obj) (hd : V A d) (hy : V A y) :
    D A (fun t => LowerHits M g (d t) (y t)) := by
  apply D.ex
  exact (dBelow (V.last A) hd.up).and
    ((vSecond ((V.const g).rd (V.last A))).eq hy.up)

/-- Covers the actual lower-degree image by oracle-machine codes, not by
an external enumeration or a chosen representative from every class. -/
theorem lower_miss (w : Ultra M Y W) (avoid : AvoidsEnumerations M W)
    (g d : M.obj) (hd : M.mem d (Deg M)) :
    Big M W fun y => ¬ LowerHits M g d y := by
  obtain ⟨r,rfl⟩ := (deg_spec _).mp hd
  let P := fun i y => ∃ z : Real M, Gives r z i ∧
    Second M (read M g (degree z)) = y
  have a := avoid P (by
    intro Γ A i y vi vy
    apply D.exR
    let z := RV.view (V.last A)
    exact (dGives (RV.const r) z vi.up).and
      ((vSecond ((V.const g).rd (V.degree z))).eq vy.up))
    (by rintro i x y ⟨a,ha,rfl⟩ ⟨b,hb,rfl⟩; rw [gives_unique ha hb])
  apply w.mono a
  rintro y _ h ⟨_,⟨a,b,rfl,e,k⟩,t⟩
  obtain ⟨i,j⟩ := codes_cover (k.trans ((degree_eq _ _).mp e).2)
  exact h ⟨i,a,j,t⟩

/-- Reverse product obstruction for any internal carrier, once its second
factor avoids countable ranges in the model. Commutes is not assumed here. -/
theorem reverse_strict_of_enumeration_avoidance
    (ad : AD M) (l : Ultra M (Deg M) L) (m : Martin M L)
    (w : Ultra M Y W) (avoid : AvoidsEnumerations M W)
    (t : TensorLaw M (Deg M) Y L W T) :
    Strict M (ProdObj M (Deg M) Y) T (Deg M) L := by
  refine ⟨l,tensor_first l w t,?_⟩
  rintro ⟨g,mg,e⟩
  let p := fun z => LowerHits M g (First M z) (Second M z)
  have d : D (base M) p := dLowerHits g (vFirst (V.root M)) (vSecond (V.root M))
  have dec {Γ : Type u} {A : Ctx M Γ} {x : Γ → M.obj} (v : V A x) :
      V A (fun t => First M (read M g (x t))) :=
    vFirst ((V.const g).rd v)
  have dom := dominates ad _ (dec (V.root M)) (fun x h => first_mem (mg.2 x h)) (by
    intro r
    have dr := dBelow (V.const (degree r)) (vFirst (V.root M))
    apply (cone_big l m (dBelow (V.const (degree r)) (dec (V.root M)))).mp
    apply (big_pull l t.1 mg e dr).mp
    apply (tensor_big l w t dr).mpr
    exact l.mono ((cone_big l m (dBelow (V.const (degree r)) (V.root M))).mpr
      ⟨r,fun x h => (below_iff _ _).mpr h⟩)
      (fun x _ h => w.all fun y _ => by rwa [first_ord]))
  have full : Big M T p := by
    apply (big_pull l t.1 mg e d).mpr
    apply (cone_big l m (dLowerHits g (dec (V.root M))
      (vSecond ((V.const g).rd (V.root M))))).mpr
    obtain ⟨b,hb⟩ := dom
    exact ⟨b,fun x hx => ⟨degree x,hb x hx,rfl⟩⟩
  have empty : Big M T (fun z => ¬ p z) := by
    apply (tensor_big l w t d.neg).mpr
    apply l.all
    intro x hx
    exact w.mono (lower_miss w avoid g x hx) fun y _ h => by
      simpa only [p,first_ord,second_ord] using h
  obtain ⟨_,_,bad⟩ := t.1.witness (t.1.combine full empty (r:=fun _ => False)
    (fun _ _ h k => k h))
  exact bad.elim


/-- A reduction in the first coordinate extends to the ordered product
without altering the second carrier, law, or chosen graph. -/
theorem tensor_map_first {X' U' T' : M.obj}
    (u : Ultra M X U) (u' : Ultra M X' U') (w : Ultra M Y W)
    (a : TensorLaw M X Y U W T) (b : TensorLaw M X' Y U' W T')
    (q : Projects M X U X' U') : Projects M (ProdObj M X Y) T (ProdObj M X' Y) T' := by
  obtain ⟨f,hf,h⟩ := q
  let F := fun p => M.ordered (read M f (First M p)) (Second M p)
  have d : V (base M) F :=
    (((V.const f).rd (vFirst (V.root M))).ord (vSecond (V.root M)))
  obtain ⟨g,hg,e⟩ := realize (ProdObj M X Y) (ProdObj M X' Y) F d
    (fun p hp => pair_mem (hf.2 _ (first_mem hp)) (second_mem hp))
  refine ⟨g,hg,fun A ha => ?_⟩
  rw [b.2 _ ha,a.2 _ (inv_sub _ _ _)]
  unfold ProductTest
  apply (big_pull u u' hf h ((dBig W
    (((V.root M).up.ord (V.last (base M))).mem (V.const A))))).trans
  exact big_congr u fun x hx => big_congr w fun y hy => by
    rw [inv_spec,e _ (pair_mem hx hy)]
    simp only [F,first_ord,second_ord,and_iff_right (pair_mem hx hy)]

/-- Both reductions of §8.6.2(1), with the two analytic inputs made explicit.
Uniformity is required in the forward direction only and countable-range
avoidance for Martin measure in the reverse direction only. -/
theorem absorption_iff_of_sections_and_avoidance
    (ad : AD M) (l : Ultra M (Deg M) L) (m : Martin M L)
    (w : Ultra M (Deg M) W) (t : TensorLaw M (Deg M) (Deg M) W L T)
    (uniform : Strict M (Deg M) L (Deg M) W → UniformSections M W L)
    (avoid : AvoidsEnumerations M L) :
    Strict M (Deg M) L (Deg M) W ↔
      Projects M (ProdObj M (Deg M) (Deg M)) T (Deg M) L ∧
      Projects M (Deg M) L (ProdObj M (Deg M) (Deg M)) T := by
  constructor
  · intro strict
    obtain ⟨f,mf,q⟩ := strict.2.1
    obtain ⟨g,mg,_,p⟩ := pair_projects w l m mf q (uniform strict) t
    exact ⟨tensor_second w l t,⟨g,mg,p⟩⟩
  · rintro ⟨_,p⟩
    refine ⟨w,p.trans (tensor_first w l t),?_⟩
    intro q
    obtain ⟨T',t'⟩ := tensor_exists l l
    have R := reverse_strict_of_enumeration_avoidance ad l m l avoid t'
    exact R.2.2 (p.trans (tensor_map_first w l l t t' q))

end IU862.Native
end
