import IU862FairUnique
import IU862ClopenTransfer

open IU16410 IU823FO IU882 Classical
noncomputable section
namespace IU862.Native.Bridge
open IU862.Native.Arithmetic IU862.Native.Iteration IU862.Native.Iteration.Raw
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ} {μ : M.obj}
set_option maxHeartbeats 4000000
set_option maxRecDepth 5800

theorem orbit_fair_cylinders (p : NativeFair M μ) (n : N M) (x y : Real M) :
    IU823FO.read M μ (TapeCylinder M n x) = IU823FO.read M μ (TapeCylinder M n y) := by
  obtain ⟨k,h,r⟩ := native_fair_cylinder p n x
  obtain ⟨l,g,s⟩ := native_fair_cylinder p n y
  rw [twoPower_unique_native h g] at r
  exact liftCut_inj (p.1.1.2 _ (native_borel_cylinder n x))
    (p.1.1.2 _ (native_borel_cylinder n y)) (IU822Internal.Budget.rational_unique (native_zf M) r s)

def orbitFlip (n : N M) (x : Real M) :=
  ChildTape M x n (if bit x n = 0 then 1 else 0)

theorem orbitFlip_rv (n : N M) {x : Γ → Real M} (d : RV A x) :
    RV A (fun t => orbitFlip n (x t)) :=
  rvChildTape d (Num.const n) (Num.cond ((d.bit.call (Num.const n)).eq (Num.const 0))
    (Num.const 1) (Num.const 0))

theorem orbitFlip_bit (n : N M) (x : Real M) (i : N M) :
    bit (orbitFlip n x) i = if i = n then (if bit x n = 0 then 1 else 0) else bit x i := by
  rw [orbitFlip,child_tape_bit]
  by_cases h : bit x n = 0 <;> simp [h,IU823FO.bool,nz]

theorem orbitFlip_invol (n : N M) (x : Real M) : orbitFlip n (orbitFlip n x) = x := by
  apply Real.by_bit
  intro i
  by_cases h : i = n
  · subst i
    rcases two_bits x n with e|e <;> simp [orbitFlip_bit,e,nz]
  · rw [orbitFlip_bit,ite_eq_right h,orbitFlip_bit,ite_eq_right h]

theorem orbitFlip_tail (n : N M) (x : Real M) : E0 x (orbitFlip n x) := by
  refine ⟨S n,fun i hi => ?_⟩
  rw [orbitFlip_bit,ite_eq_right (ne_of_lt (Sle.mp hi)).symm]

theorem orbitFlip_prefix (n : N M) {k : N M} {x y : Real M} (h : TapePrefix M k x y) :
    TapePrefix M k (orbitFlip n x) (orbitFlip n y) := by
  intro i hi
  rw [orbitFlip_bit,orbitFlip_bit]
  by_cases e : i = n
  · subst i
    rw [h n hi]
  · rw [ite_eq_right e,ite_eq_right e,h i hi]

theorem orbitFlip_mass (p : NativeFair M μ) (n : N M)
    {E F : M.obj} (e : M.mem E (ActualBorel M)) (f : M.mem F (ActualBorel M))
    (h : ∀ x : Real M, M.mem x.v E ↔ M.mem (orbitFlip n x).v F) :
    IU823FO.read M μ E = IU823FO.read M μ F := by
  obtain ⟨g,m,c,r⟩ := continuous_tape_graph (F := orbitFlip n)
    (orbitFlip_rv n (RV.view (V.root M))) (fun k => ⟨k,fun _ _ => orbitFlip_prefix n⟩)
  obtain ⟨ν,v,t⟩ := continuous_probability m c p.1
  have pre (k : N M) (x : Real M) :
      inv M (C M) g (TapeCylinder M k x) = TapeCylinder M k (orbitFlip n x) := by
    apply M.ext
    intro z
    rw [inv_spec,tapeCylinder_spec k (orbitFlip n x)]
    apply and_congr_right
    intro hz
    obtain ⟨y,rfl⟩ := native_point hz
    rw [r,tapeCylinder_spec,view_eq,view_eq,and_iff_right ((C_spec _).mpr ⟨_,rfl⟩)]
    exact ⟨fun h => by simpa only [orbitFlip_invol] using orbitFlip_prefix n h,
      fun h => by simpa only [orbitFlip_invol] using orbitFlip_prefix n h⟩
  have eq : ν = μ := by
    apply probability_eq_of_cylinders v p.1
    intro k x
    rw [t _ (native_borel_cylinder _ _),pre]
    exact orbit_fair_cylinders p _ _ _
  have i : inv M (C M) g F = E := by
    apply M.ext
    intro z
    rw [inv_spec]
    by_cases l : M.mem z (C M)
    · obtain ⟨y,rfl⟩ := native_point l
      rw [and_iff_right l,r,h]
    · exact iff_of_false (fun u => l u.1) (fun u => l (((actualBorel_spec _).mp e).1 _ u))
  rw [← i,← t F f,eq]

def OrbitInvariant (M : Model.{u}) (G : M.obj) :=
  ∀ x y : Real M, E0 x y → (M.mem x.v G ↔ M.mem y.v G)

theorem orbit_child_swap (n : N M) (x y : Real M) :
    M.mem y.v (TapeCylinder M (S n) (ChildTape M x n 0)) ↔
    M.mem (orbitFlip n y).v (TapeCylinder M (S n) (ChildTape M x n 1)) := by
  have t (a b : Real M) : TapePrefix M (S n) a b ↔ TapePrefix M (S n) b a :=
    ⟨fun e i hi => (e i hi).symm,fun e i hi => (e i hi).symm⟩
  have eq : TapePrefix M n (orbitFlip n y) x ↔ TapePrefix M n y x := by
    unfold TapePrefix
    apply forall_congr'
    intro i
    apply forall_congr'
    intro hi
    rw [orbitFlip_bit,ite_eq_right (ne_of_lt hi)]
  rw [tapeCylinder_spec,tapeCylinder_spec,view_eq,view_eq,
    and_iff_right ((C_spec _).mpr ⟨_,rfl⟩),and_iff_right ((C_spec _).mpr ⟨_,rfl⟩),
    t _ y,t _ (orbitFlip n y),tape_prefix_to_child,tape_prefix_to_child,eq,orbitFlip_bit]
  by_cases h : bit y n = 0 <;> simp [h,IU823FO.bool,nz,Ne.symm (@nz M)]

theorem orbit_equal_children (p : NativeFair M μ) {G : M.obj}
    (g : M.mem G (ActualBorel M)) (j : OrbitInvariant M G) (n : N M) (x : Real M) :
    IU823FO.read M μ (TapeMeet M G (TapeCylinder M (S n) (ChildTape M x n 0))) =
    IU823FO.read M μ (TapeMeet M G (TapeCylinder M (S n) (ChildTape M x n 1))) := by
  apply orbitFlip_mass p n (borel_meet g (native_borel_cylinder _ _))
    (borel_meet g (native_borel_cylinder _ _))
  intro y
  rw [tapeMeet_spec,tapeMeet_spec,j _ _ (orbitFlip_tail n y),orbit_child_swap]

private theorem orbit_double_sub {L R : M.obj}
    (l : M.mem L (NumberCuts M)) (r : M.mem R (NumberCuts M))
    (bl : M.sub L (CutOne M)) (br : M.sub R (CutOne M))
    (h : CutAdd M L L = CutAdd M R R) : M.sub L R := by
  rcases cut_comparable l r with t|t
  · exact t
  apply bounded_cut_cancel _ _ _ l r r bl br br
  rw [← h]
  exact cut_add_mono l r l l (fun _ a => a) t

theorem orbit_probability_partition (p : BorelProbability M μ)
    {E F G : M.obj} (q : Partition2 M E F G)
    (f : M.mem F (ActualBorel M)) (g : M.mem G (ActualBorel M)) :
    IU823FO.read M μ E = CutAdd M (IU823FO.read M μ F) (IU823FO.read M μ G) := by
  have e : E = TapeUnion M F G := M.ext _ _ fun x =>
    (q.1 _).trans (tapeUnion_spec _ _ x).symm
  rw [e,probability_add_two p f g q.2]

theorem orbit_probability_children (p : BorelProbability M μ)
    (n : N M) (x : Real M) :
    IU823FO.read M μ (TapeCylinder M n x) = CutAdd M
      (IU823FO.read M μ (TapeCylinder M (S n) (ChildTape M x n 0)))
      (IU823FO.read M μ (TapeCylinder M (S n) (ChildTape M x n 1))) := by
  have e (k : N M) (r : Real M) : TapeMeet M (C M) (TapeCylinder M k r) = TapeCylinder M k r :=
    (meet_sym _ _).trans (meet_top (native_borel_cylinder _ _))
  have t := partition_cylinder_meet (C M) n x
  simp only [e] at t
  exact orbit_probability_partition p t (native_borel_cylinder _ _) (native_borel_cylinder _ _)

def OrbitIndependent (M : Model.{u}) (μ G E : M.obj) :=
  IU823FO.read M μ (TapeMeet M G E) = CutMul M (IU823FO.read M μ G) (IU823FO.read M μ E)

theorem dOrbitIndependent (μ G : M.obj) {E : Γ → M.obj} (d : V A E) :
    D A (fun a => OrbitIndependent M μ G (E a)) :=
  ((V.const μ).rd (vTapeMeet (V.const G) d)).eq
    (vCutOp true (V.const _) ((V.const μ).rd d))

theorem orbit_independent_cylinders (p : NativeFair M μ) {G : M.obj}
    (g : M.mem G (ActualBorel M)) (j : OrbitInvariant M G) (n : N M) :
    ∀ x : Real M, OrbitIndependent M μ G (TapeCylinder M n x) := by
  have m := p.1
  have gn := m.1.2 _ g
  apply D.ind (r := fun k => ∀ x : Real M, OrbitIndependent M μ G (TapeCylinder M k x)) _ _ _ n
  · apply D.allR
    exact dOrbitIndependent _ _
      (rvTapeCylinder (Num.norm (V.root M)).up (RV.view (V.last _)))
  · intro x
    rw [OrbitIndependent,tapeCylinder_zero,meet_top g,m.2.2.1,cut_mul_one gn]
  · intro k ih x
    let a := ChildTape M x k 0
    let b := ChildTape M x k 1
    have c := native_borel_cylinder (S k) a
    have d := native_borel_cylinder (S k) b
    have ca := m.1.2 _ c
    have ha := m.1.2 _ (borel_meet g c)
    have h := ih x
    rw [OrbitIndependent,orbit_probability_partition m (partition_cylinder_meet G k x)
      (borel_meet g c) (borel_meet g d),orbit_probability_children m k x,
      ← orbit_equal_children p g j k x,← orbit_fair_cylinders p (S k) a b,
      cut_left_distrib gn ca ca] at h
    have hc := cutMul_mem gn ca
    have l := probability_cut_bounded m (borel_meet g c)
    have t := cut_mul_mono_right_slice gn ca (cutOne_mem M) (probability_cut_bounded m c)
    rw [cut_mul_one gn] at t
    have r := fun z hz => probability_cut_bounded m g z (t z hz)
    have eq : OrbitIndependent M μ G (TapeCylinder M (S k) a) :=
      M.ext _ _ fun z =>
        ⟨orbit_double_sub ha hc l r h z,orbit_double_sub hc ha r l h.symm z⟩
    have child : x = a ∨ x = b := by
      rcases two_bits x k with e|e
      · left
        apply Real.by_bit
        intro i
        by_cases u : i = k
        · subst i
          simp [a,child_tape_bit,e,IU823FO.bool]
        · rw [show a = ChildTape M x k 0 from rfl,child_tape_bit,ite_eq_right u]
      · right
        apply Real.by_bit
        intro i
        by_cases u : i = k
        · subst i
          simp [b,child_tape_bit,e,IU823FO.bool,nz]
        · rw [show b = ChildTape M x k 1 from rfl,child_tape_bit,ite_eq_right u]
    rcases child with e|e
    · rw [e]
      exact eq
    · rw [e,OrbitIndependent,← orbit_equal_children p g j k x,← orbit_fair_cylinders p (S k) a b]
      exact eq

theorem orbit_independent_partition (p : BorelProbability M μ) {G E F H : M.obj}
    (g : M.mem G (ActualBorel M)) (f : M.mem F (ActualBorel M)) (h : M.mem H (ActualBorel M))
    (q : Partition2 M E F H) (a : OrbitIndependent M μ G F) (b : OrbitIndependent M μ G H) :
    OrbitIndependent M μ G E := by
  have u : Partition2 M (TapeMeet M G E) (TapeMeet M G F) (TapeMeet M G H) := by
    constructor
    · intro y
      rw [tapeMeet_spec,tapeMeet_spec,tapeMeet_spec,q.1,and_or_left]
    · intro y hy
      rw [tapeMeet_spec,tapeMeet_spec] at hy
      exact q.2 _ ⟨hy.1.2,hy.2.2⟩
  unfold OrbitIndependent at a b ⊢
  rw [orbit_probability_partition p u (borel_meet g f) (borel_meet g h),
    orbit_probability_partition p q f h,a,b,cut_left_distrib (p.1.2 _ g) (p.1.2 _ f) (p.1.2 _ h)]

theorem orbit_independent_clopen (p : NativeFair M μ) {G E : M.obj}
    (g : M.mem G (ActualBorel M)) (j : OrbitInvariant M G) (e : InternallyClopen M E) :
    OrbitIndependent M μ G E := by
  have dep (m : N M) : ∀ k : N M, TapeLocal M E (plus k m) → ∀ x : Real M,
      OrbitIndependent M μ G (TapeMeet M E (TapeCylinder M k x)) := by
    apply D.ind (r := fun t => ∀ k : N M, TapeLocal M E (plus k t) → ∀ x : Real M,
      OrbitIndependent M μ G (TapeMeet M E (TapeCylinder M k x))) _ _ _ m
    · apply D.allN
      let i := Num.norm (V.root M)
      let u := Num.norm (V.last (base M))
      apply D.imp (dTapeLocal (V.const E) (u.add i.up))
      apply D.allR
      exact dOrbitIndependent _ _ (vTapeMeet (V.const E)
        (rvTapeCylinder u.up (RV.view (V.last _))))
    · intro k l x
      rw [p0] at l
      have eq (y : M.obj) (hy : M.mem y (TapeCylinder M k x)) : M.mem x.v E ↔ M.mem y E := by
        obtain ⟨cy,py⟩ := (tapeCylinder_spec _ _ _).mp hy
        obtain ⟨t,rfl⟩ := (C_spec _).mp cy
        rw [view_eq] at py
        exact l x t py
      by_cases h : M.mem x.v E
      · have a : TapeMeet M E (TapeCylinder M k x) = TapeCylinder M k x :=
          M.ext _ _ fun y => (tapeMeet_spec _ _ _).trans
            ⟨And.right,fun hy => ⟨(eq _ hy).mp h,hy⟩⟩
        rw [a]
        exact orbit_independent_cylinders p g j _ _
      · have a : TapeMeet M E (TapeCylinder M k x) = M.empty :=
          M.ext _ _ fun y => (tapeMeet_spec _ _ _).trans
            (iff_of_false (fun hy => h ((eq _ hy.2).mpr hy.1)) (M.empty_spec _))
        rw [a,OrbitIndependent,meet_sym,meet_empty_left,p.1.2.1,cut_mul_zero (p.1.1.2 _ g)]
    · intro i ih k l x
      rw [ps,← sp] at l
      exact orbit_independent_partition p.1 g
        (borel_meet (clopen_is_borel e) (native_borel_cylinder _ _))
        (borel_meet (clopen_is_borel e) (native_borel_cylinder _ _))
        (partition_cylinder_meet E k x) (ih _ l _) (ih _ l _)
  obtain ⟨m,d⟩ := e.2
  have h := dep m 0 (by rwa [zp]) (blank M)
  rwa [tapeCylinder_zero,meet_top (clopen_is_borel e)] at h

/-- Continuity from above applied to the intersections with decreasing
clopen neighborhoods. This direction of the closed-set estimate suffices. -/
theorem orbit_closed_estimate (p : NativeFair M μ) {K G : M.obj}
    (k : M.mem K (ActualBorel M)) (closed : ModelOpen M (ClopenDiff M (C M) K))
    (g : M.mem G (ActualBorel M)) (j : OrbitInvariant M G) :
    M.sub (CutMul M (IU823FO.read M μ G) (IU823FO.read M μ K))
      (IU823FO.read M μ (TapeMeet M G K)) := by
  let O := ClopenDiff M (C M) K
  let H := fun n : N M => ClopenDiff M (C M) (OpenTile M O n)
  have c (n : N M) : InternallyClopen M (H n) :=
    clopenDiff_clopen (clopen_full M) (openTile_clopen _ _)
  have incl (n : N M) : M.sub K (H n) := by
    intro x hx
    exact (clopenDiff_spec _ _ _).mpr ⟨((actualBorel_spec _).mp k).1 _ hx,fun h =>
      ((clopenDiff_spec _ _ _).mp (openTile_sub O n _ h)).2 hx⟩
  obtain ⟨F,f,d⟩ := realize M.omega (ActualBorel M) _
    (vTapeMeet (V.const G) (vClopenDiff (V.const (C M))
      (vOpenTile (V.const O) (Num.norm (V.root M)))))
    (fun i _ => borel_meet g (clopen_is_borel (c (asN M i))))
  have readF (i : N M) : IU823FO.read M F i.v = TapeMeet M G (H i) := by
    rw [d _ i.ok,asN_v]
  have dec : Decreasing M F := by
    intro i l h y hy
    rw [readF,tapeMeet_spec,clopenDiff_spec] at hy ⊢
    exact ⟨hy.1,hy.2.1,fun t => hy.2.2 (openTile_increasing O h _ t)⟩
  have eq (x : M.obj) : M.mem x (TapeMeet M G K) ↔
      ∀ i : N M, M.mem x (IU823FO.read M F i.v) := by
    rw [tapeMeet_spec]
    constructor
    · intro h i
      rw [readF,tapeMeet_spec]
      exact ⟨h.1,incl i _ h.2⟩
    · intro h
      have t := h 0
      rw [readF,tapeMeet_spec,clopenDiff_spec] at t
      refine ⟨t.1,?_⟩
      by_contra no
      obtain ⟨i,hi⟩ := (openTile_union closed.1 closed.2 x).mp
        ((clopenDiff_spec _ _ _).mpr ⟨t.2.1,no⟩)
      have q := h i
      rw [readF,tapeMeet_spec,clopenDiff_spec] at q
      exact q.2.2 hi
  have u := probability_continuity_above p.1 bounded_cut_cancel F _ f (borel_meet g k) dec eq
  apply u.2.2 _ (cutMul_mem (p.1.1.2 _ g) (p.1.1.2 _ k))
  intro i
  rw [values_read,readF,orbit_independent_clopen p g j (c i)]
  exact cut_mul_mono_right_slice (p.1.1.2 _ g) (p.1.1.2 _ k) (p.1.1.2 _ (clopen_is_borel (c i)))
    (probability_mono p.1 k (clopen_is_borel (c i)) (incl i))

private theorem orbit_positive_point {L : M.obj} (l : M.mem L (NumberCuts M)) (h : L ≠ M.empty) :
    ∃ q : QPos M, cutHas L q := by
  by_contra no
  apply h
  apply M.ext
  intro x
  refine iff_of_false (fun hx => no ⟨qRead M x,?_⟩) (M.empty_spec x)
  rwa [cutHas,qCode_read (((numerical_cut_spec _).mp l).1 _ hx)]

theorem orbit_closed_full (p : NativeFair M μ) {K B : M.obj}
    (k : M.mem K (ActualBorel M)) (closed : ModelOpen M (ClopenDiff M (C M) K))
    (pos : IU823FO.read M μ K ≠ M.empty)
    (b : M.mem B (ActualBorel M)) (j : OrbitInvariant M B) (s : M.sub K B) :
    IU823FO.read M μ B = CutOne M := by
  let G := ClopenDiff M (C M) B
  have g : M.mem G (ActualBorel M) := (actualBorel_sigma M).2.2.1 _ b
  have gj : OrbitInvariant M G := by
    intro x y e
    rw [clopenDiff_spec,clopenDiff_spec,j _ _ e,
      and_iff_right ((C_spec _).mpr ⟨_,rfl⟩),and_iff_right ((C_spec _).mpr ⟨_,rfl⟩)]
  have gh : IU823FO.read M μ G = M.empty := by
    by_contra h
    have t := orbit_closed_estimate p k closed g gj
    have eq : TapeMeet M G K = M.empty := M.ext _ _ fun x =>
      (tapeMeet_spec _ _ x).trans (iff_of_false (fun z =>
        ((clopenDiff_spec _ _ _).mp z.1).2 (s x z.2)) (M.empty_spec _))
    rw [eq,p.1.2.1] at t
    have gn := p.1.1.2 _ g
    have kn := p.1.1.2 _ k
    obtain ⟨q,hq⟩ := orbit_positive_point gn h
    obtain ⟨r,hr⟩ := orbit_positive_point kn pos
    exact M.empty_spec _ (t _ ((cutMul_has gn kn _).mpr ⟨q,r,hq,hr,q_half_lt (qMul q r)⟩))
  have u := probability_complement_sum p.1 b
  rw [gh,cut_add_zero (p.1.1.2 _ b)] at u
  exact u

/-- Replace the initial segment of length lo i by the word hi i. -/
def orbitWrite (i : N M) (x : Real M) :=
  tape fun j => if j < lo i then bit (WordTape (hi i)) j else bit x j

theorem orbitWrite_rv {i : Γ → N M} {x : Γ → Real M} (u : Num A i) (d : RV A x) :
    RV A (fun a => orbitWrite (i a) (x a)) := by
  apply FnV.tape
  let j := Num.norm (V.last A)
  exact Num.cond (j.lt u.lo.up) ((rvWordTape u.hi).up.bit.call j) (d.up.bit.call j)

theorem orbitWrite_bit (i : N M) (x : Real M) (j : N M) :
    bit (orbitWrite i x) j = if j < lo i then bit (WordTape (hi i)) j else bit x j := by
  have d : FnV (base M) (fun _ j =>
      if j < lo i then bit (WordTape (hi i)) j else bit x j) := by
    let t := Num.norm (V.last (base M))
    exact Num.cond (t.lt (Num.const _)) ((RV.const _).bit.call t) ((RV.const _).bit.call t)
  rw [orbitWrite,(d.internal M.empty).bit_tape]
  split <;> exact bit_bool _ _

theorem orbitWrite_exists (x y : Real M) : E0 x y ↔ ∃ i : N M, orbitWrite i x = y := by
  constructor
  · rintro ⟨n,h⟩
    let w := IU821FO.Cyl y n
    have agree : TapePrefix M n y (WordTape w) := IU821FO.agreeCyl (wordTape_in w)
    refine ⟨cp n w,Real.by_bit ?_⟩
    intro j
    rw [orbitWrite_bit,lo_cp,hi_cp]
    rcases split_lt j n with l|l
    · rw [ite_eq_left l,agree j l]
    · rw [ite_eq_right (nlt l),h j l]
  · rintro ⟨i,rfl⟩
    refine ⟨lo i,fun j l => ?_⟩
    rw [orbitWrite_bit,ite_eq_right (nlt l)]

def orbitPatch (M : Model.{u}) (K : M.obj) (i : N M) :=
  collect M (fun x => M.mem x (C M) ∧ M.mem (orbitWrite i (view M x)).v K)

theorem orbitPatch_spec (K : M.obj) (i : N M) (x : M.obj) :
    M.mem x (orbitPatch M K i) ↔ M.mem x (C M) ∧ M.mem (orbitWrite i (view M x)).v K :=
  collect_spec _ (sep _ ((orbitWrite_rv (Num.const i) (RV.view (V.root M))).v.mem (V.const K))) x

theorem vOrbitPatch (K : M.obj) {i : Γ → N M} (d : Num A i) :
    V A (fun t => orbitPatch M K (i t)) := by
  apply V.spec (r := fun a z => ∀ x, M.mem x z ↔
    M.mem x (C M) ∧ M.mem (orbitWrite (i a) (view M x)).v K)
  · apply D.all
    exact ((V.last _).mem (V.last A).up).iff (((V.last _).mem (V.const _)).and
      ((orbitWrite_rv d.up.up (RV.view (V.last _))).v.mem (V.const K)))
  · exact fun a z => ⟨fun h => M.ext _ _ fun x =>
      (h x).trans (orbitPatch_spec _ _ x).symm,fun h => h.symm ▸ orbitPatch_spec _ _⟩

theorem orbitPatch_borel {K : M.obj} (k : M.mem K (ActualBorel M)) (i : N M) :
    M.mem (orbitPatch M K i) (ActualBorel M) := by
  have cont (n : N M) : ∃ m : N M, ∀ x y, TapePrefix M m x y →
      TapePrefix M n (orbitWrite i x) (orbitWrite i y) := by
    refine ⟨n,fun x y t j l => ?_⟩
    rw [orbitWrite_bit,orbitWrite_bit,t j l]
  obtain ⟨f,m,c,e⟩ := continuous_tape_graph (F := orbitWrite i)
    (orbitWrite_rv (Num.const i) (RV.view (V.root M))) cont
  have a : orbitPatch M K i = inv M (C M) f K := by
    apply M.ext
    intro x
    rw [orbitPatch_spec,inv_spec]
    apply and_congr_right
    intro h
    obtain ⟨y,rfl⟩ := native_point h
    rw [view_eq,e]
  rw [a]
  exact preim_borel m c k

theorem orbit_borel {K : M.obj} (k : M.mem K (ActualBorel M)) :
    ∃ B, M.mem B (ActualBorel M) ∧ ∀ x : Real M,
      M.mem x.v B ↔ ∃ y : Real M, M.mem y.v K ∧ E0 x y := by
  obtain ⟨F,f,h⟩ := realize M.omega (ActualBorel M) _
    (vOrbitPatch K (Num.norm (V.root M))) (fun _ _ => orbitPatch_borel k _)
  refine ⟨_,(actualBorel_sigma M).2.2.2 _ f,fun x => ?_⟩
  have cx := (C_spec _).mpr (show ∃ y : Real M, x.v = y.v from ⟨x,rfl⟩)
  rw [rosterUnion_spec,and_iff_right cx]
  constructor
  · rintro ⟨i,t⟩
    rw [h _ i.ok,asN_v,orbitPatch_spec,view_eq] at t
    exact ⟨_,t.2,(orbitWrite_exists _ _).mpr ⟨i,rfl⟩⟩
  · rintro ⟨y,t,g⟩
    obtain ⟨i,rfl⟩ := (orbitWrite_exists _ _).mp g
    exact ⟨i,by rw [h _ i.ok,asN_v,orbitPatch_spec,view_eq];exact ⟨cx,t⟩⟩

/-- A positive closed native subset yields a full Borel set, pointwise
in the same translated degrees. All word and depth quantifiers use M. -/
theorem fair_orbit_full {K : M.obj} (p : NativeFair M μ) (a : Real M)
    (k : M.mem K (ActualBorel M)) (closed : ModelOpen M (ClopenDiff M (C M) K))
    (pos : IU823FO.read M μ K ≠ M.empty) :
    ∃ B, M.mem B (ActualBorel M) ∧ IU823FO.read M μ B = CutOne M ∧
      ∀ x : Real M, M.mem x.v B → ∃ y : Real M,
        M.mem y.v K ∧ degree (join a x) = degree (join a y) := by
  obtain ⟨B,b,h⟩ := orbit_borel k
  have s : M.sub K B := by
    intro z hz
    obtain ⟨x,rfl⟩ := native_point (((actualBorel_spec _).mp k).1 _ hz)
    exact (h _).mpr ⟨x,hz,E0.refl _⟩
  have j : OrbitInvariant M B := by
    intro x y e
    rw [h,h]
    exact ⟨fun ⟨z,t,u⟩ => ⟨z,t,e.symm.trans u⟩,fun ⟨z,t,u⟩ => ⟨z,t,e.trans u⟩⟩
  refine ⟨B,b,orbit_closed_full p k closed pos b j s,fun x hx => ?_⟩
  obtain ⟨y,t,u⟩ := (h x).mp hx
  exact ⟨y,t,u.translate a⟩

theorem fair_closed_shifted {K E : M.obj} (p : NativeFair M μ) (a : Real M)
    (e : M.sub E (Deg M)) (k : M.mem K (ActualBorel M))
    (closed : ModelOpen M (ClopenDiff M (C M) K)) (pos : IU823FO.read M μ K ≠ M.empty)
    (sub : ∀ x : Real M, M.mem x.v K → M.mem (degree (join a x)) E) :
    M.mem E (shiftedLaw a μ) := by
  obtain ⟨B,b,u,d⟩ := fair_orbit_full p a k closed pos
  refine (shiftedLaw_spec _ _ _).mpr ⟨e,B,b,u,fun x hx => ?_⟩
  obtain ⟨y,t,h⟩ := d x hx
  rw [h]
  exact sub y t

end IU862.Native.Bridge
end
