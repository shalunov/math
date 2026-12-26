import FullRelations

/-! The identification of the model's K with the ambient aleph at
omega-one. This uses the model's own internal aleph enumeration, its
cardinal preservation, and representation of subsets, without an
assumed identification of any cardinal. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1900000
universe u
namespace IU16410.ModelTrace
open NameProof Cardinal Ordinal InvariantsUniversality.OmittedGroup

theorem segment_size {M : ZFCModel.{u}} {a : M.obj} (ha : M.isTrans a)
    [IsWellOrder _ (before M a)] (x : Members M a) :
    (typein (before M a) x).card = #(Members M x.val) := by
  rw [card_typein]
  exact mk_congr ⟨fun y => ⟨y.val.val,y.property⟩,
    fun y => ⟨⟨y.val,ha _ x.property _ y.property⟩,y.property⟩,
    fun _ => rfl,fun _ => rfl⟩

theorem index_aleph {X : Type u} (r : X → X → Prop) [IsWellOrder X r]
    (f : X → Cardinal.{u}) (k : Cardinal.{u}) (hk : ℵ₀ ≤ k)
    (inc : ∀ x y, r x y → f x < f y)
    (range : ∀ c, (ℵ₀ ≤ c ∧ c < k) ↔ ∃ x, f x = c) : k = ℵ_ (type r) := by
  have values (x) := (range (f x)).mpr ⟨x,rfl⟩
  have lt {x y} (h : f x < f y) : r x y := by
    by_contra hn
    have he := Std.Trichotomous.trichotomous (r := r) x y hn (fun hy => (inc y x hy).not_ge h.le)
    exact h.ne (congrArg f he)
  have atIndex (x) : f x = ℵ_ (typein r x) := by
    induction x using (IsWellOrder.wf (r := r)).induction with
    | h x ih =>
      apply le_antisymm
      · by_contra! hlt
        obtain ⟨y,hy⟩ := (range _).mp ⟨aleph0_le_aleph _,hlt.trans (values x).2⟩
        have hyx := lt (hy.trans_lt hlt)
        exact ((typein_lt_typein r).mpr hyx).ne (aleph.injective ((ih y hyx).symm.trans hy))
      · by_contra! hlt
        obtain ⟨o,ho⟩ := mem_range_aleph_iff.mpr (values x).1
        have hox := aleph_lt_aleph.mp (ho.trans_lt hlt)
        obtain ⟨y,hy⟩ := typein_surj r (hox.trans (typein_lt_type r x))
        have hyx := (typein_lt_typein r).mp (hy.trans_lt hox)
        exact (inc y x hyx).ne ((ih y hyx).trans ((congrArg aleph hy).trans ho))
  apply le_antisymm
  · by_contra! hlt
    obtain ⟨x,hx⟩ := (range _).mp ⟨aleph0_le_aleph _,hlt⟩
    exact (typein_lt_type r x).ne (aleph.injective ((atIndex x).symm.trans hx))
  · by_contra! hlt
    obtain ⟨o,ho⟩ := mem_range_aleph_iff.mpr hk
    obtain ⟨x,hx⟩ := typein_surj r (aleph_lt_aleph.mp (ho.trans_lt hlt))
    exact (values x).2.ne ((atIndex x).trans ((congrArg aleph hx).trans ho))

variable {E : CohenExtension.{u}}

theorem Full.order (h : Full E E.ground.K) {a} (ha : E.ground.Ordinal a)
    (hs : E.ground.sub a E.ground.K) : IsWellOrder _ (before E.ground a) where
  trichotomous x y hxy hyx := Subtype.ext ((ha.2.2 _ _ x.property y.property).resolve_right
    (fun h' => h'.elim hxy hyx))
  wf := (h.restrict hs).wf

theorem Full.initial (h : Full E E.ground.K) {a} (ha : E.ground.Card a)
    (hs : E.ground.sub a E.ground.K) [IsWellOrder _ (before E.ground a)] :
    type (before E.ground a) = (#(Members E.ground a)).ord := by
  apply le_antisymm
  · by_contra! hlt
    obtain ⟨x,hx⟩ := typein_surj _ hlt
    have he := segment_size (M := E.ground) ha.1.1 x
    rw [hx,card_ord] at he
    exact (h.strict hs ha x.property).ne he.symm
  · exact ord_le.mpr (card_type _).symm.le

theorem Full.omega (h : Full E E.ground.K) :
    #(Members E.ground E.ground.omega) = ℵ₀ :=
  (h.restrict (E.ground.laws.K_spec.1.1.1.1 _ (omega_lt_K E.ground))).standard_omega

theorem Full.omegaOne (h : Full E E.ground.K) :
    #(Members E.ground E.ground.omegaOne) = ℵ₁ := by
  have sub := E.ground.laws.K_spec.1.1.1.1 _ (one_lt_K E.ground)
  have hn := E.ground.laws.omegaOne_spec
  have lo := h.strict sub hn.1 hn.2.1
  have hi := next_bound (M := E.ground) hn (h.restrict sub).wf
  rw [h.omega] at lo
  rw [h.omega,succ_aleph0] at hi
  exact le_antisymm hi (aleph_one_le_iff.mpr lo)

theorem Full.cardinal_below (h : Full E E.ground.K) {c : Cardinal.{u}}
    (hω : ℵ₀ ≤ c) (hc : c < #(Members E.ground E.ground.K)) :
    ∃ x, E.ground.mem x E.ground.K ∧ E.ground.InfiniteCard x ∧ #(Members E.ground x) = c := by
  have hk := E.ground.laws.K_spec.1.1
  have tr := hk.1.1
  let r := before E.ground E.ground.K
  let _ : IsWellOrder _ r := h.order hk.1 fun _ hx => hx
  have ho : c.ord < type r :=
    (ord_lt_ord.mpr hc).trans_eq (h.initial hk (fun _ hx => hx)).symm
  obtain ⟨x,hx⟩ := typein_surj r ho
  have size := segment_size (M := E.ground) tr x
  rw [hx,card_ord] at size
  have small (y) (hy : E.ground.mem y x.val) : #(Members E.ground y) < c := by
    let z : Members E.ground E.ground.K := ⟨y,tr _ x.property _ hy⟩
    have hl : typein r z < c.ord := ((typein_lt_typein r).mpr (show r z x from hy)).trans_eq hx
    exact (segment_size (M := E.ground) tr z).symm.trans_lt (lt_ord.mp hl)
  have sub := tr _ x.property
  have ord : E.ground.Ordinal x.val := ⟨hk.1.2.1 _ x.property,
    fun i hi => hk.1.2.1 _ (sub _ hi),fun i j hi hj => hk.1.2.2 i j (sub _ hi) (sub _ hj)⟩
  refine ⟨x.val,x.property,⟨⟨ord,?_⟩,?_⟩,size.symm⟩
  · intro y hy he
    exact (small _ hy).ne ((internal_mk (M := E.ground) he).trans size.symm)
  · rcases hk.1.2.2 _ _ x.property (omega_lt_K E.ground) with he|he|he
    · exact .inl he
    · have hω' := h.restrict (tr _ (omega_lt_K E.ground))
      obtain ⟨n,hn⟩ := hω'.nat_surjective ⟨x.val,he⟩
      have en : numeral E.ground n = x.val := congrArg Subtype.val hn
      have fin (k) : Set.Finite {y | E.ground.mem y (numeral E.ground k)} := by
        induction k with
        | zero =>
          apply Set.finite_empty.subset
          exact fun i hi => (E.ground.laws.empty_spec i hi).elim
        | succ k ih =>
          apply (ih.insert (numeral E.ground k)).subset
          intro i hi
          exact ((succ_spec (M := E.ground) _ _).mp hi).symm
      have small' : #(Members E.ground x.val) < ℵ₀ := by
        rw [← en]
        exact lt_aleph0_iff_set_finite.mpr (fin _)
      exact (small'.not_ge (hω.trans_eq size)).elim
    · exact .inr he


theorem Full.K (h : Full E E.ground.K) :
    #(Members E.ground E.ground.K) = fixedK.{u} := by
  obtain ⟨hk,f,_,inc,ran⟩ := E.ground.laws.K_spec
  have tr := hk.1.1.1
  have sub := tr _ (one_lt_K E.ground)
  have ho := E.ground.laws.omegaOne_spec.1
  let r := before E.ground E.ground.omegaOne
  let _ : IsWellOrder _ r := h.order ho.1 sub
  have idx : type r = ω₁ := by
    rw [show type r = _ from h.initial ho sub,h.omegaOne,ord_aleph]
  let F := fun x : Members E.ground E.ground.omegaOne =>
    #(Members E.ground (E.ground.app f x.val))
  have info (x : Members E.ground E.ground.omegaOne) :=
    (ran _).mpr ⟨x.val,x.property,rfl⟩
  have hinf : ℵ₀ ≤ #(Members E.ground E.ground.K) :=
    h.omega.symm.trans_le (sub_mk (M := E.ground) (tr _ (omega_lt_K E.ground)))
  have hinc (x y) (hxy : r x y) : F x < F y :=
    h.strict (tr _ (info y).1) (info y).2.1 (by
      exact (inc _ _ x.property y.property).mp hxy)
  have range (c) : (ℵ₀ ≤ c ∧ c < #(Members E.ground E.ground.K)) ↔ ∃ x, F x = c := by
    constructor
    · rintro ⟨hω,hc⟩
      obtain ⟨x,hx,hcard,he⟩ := h.cardinal_below hω hc
      obtain ⟨i,hi,rfl⟩ := (ran _).mp ⟨hx,hcard⟩
      exact ⟨⟨i,hi⟩,he⟩
    · rintro ⟨x,rfl⟩
      refine ⟨?_,h.strict (fun _ hx => hx) hk.1 (info x).1⟩
      rcases (info x).2.2 with he|he
      · unfold F
        rw [he,h.omega]
      · exact h.omega.symm.trans_le (sub_mk (M := E.ground) ((info x).2.1.1.1 _ he))
  exact (index_aleph r F _ hinf hinc range).trans (congrArg aleph idx)

theorem lift_size (E : CohenExtension.{u}) (A : E.ground.obj) :
    #(Members E.ground A) = #(Members E.extension (E.includeGround A)) := by
  let f : Members E.ground A → Members E.extension (E.includeGround A) :=
    fun x => ⟨_,(lift_mem E _ _).mpr x.property⟩
  apply mk_congr
  refine Equiv.ofBijective f ⟨?_,?_⟩
  · intro x y he
    exact Subtype.ext (E.injective _ _ (congrArg Subtype.val he))
  · intro z
    obtain ⟨x,hx,he⟩ := (E.membership _ _).mp z.property
    exact ⟨⟨x,hx⟩,Subtype.ext he⟩

theorem Full.continuum (h : Full E E.ground.K) : fixedK.{u} = 2 ^ ℵ₀ := by
  have hk := lift_size E E.ground.K
  have hω := (h.restrict (E.ground.laws.K_spec.1.1.1.1 _ (omega_lt_K E.ground))).power
  rw [(E.preserve E.ccc).K,h.K] at hk
  rw [(E.preserve E.ccc).omega,mk_set,h.omega] at hω
  exact hk.trans ((internal_mk (extension_continuum E)).symm.trans hω.symm)

end IU16410.ModelTrace
