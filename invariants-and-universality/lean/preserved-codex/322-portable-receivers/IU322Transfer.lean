import IU322Internal

/-! Apply the finite unordered classification to an arbitrary internal
answer graph on the image of the very same internal copy. -/
open IU823FO IU16410 Set Function
open scoped Classical
noncomputable section
namespace IU322.Internal
universe u
variable (M : Model.{u})

def imagePair (e : M.obj) (x : Vec M) := upair M (read M e ∘ x)
def answer (e g : M.obj) (x : Vec M) := read M g (imagePair M e x)

/-- A comparison is transported by a finite witness for its four columns. -/
def rel (e g : M.obj) (p q : P) :=
  ∃ x y, Legal M x ∧ Legal M y ∧
    closed M (joint M x y) = IU321.shape (IU321.joint p q) ∧
    answer M e g x = answer M e g y

variable (e g : M.obj)
variable (mixed : ∀ x y u v, Legal M x → Legal M y → Legal M u → Legal M v →
  closed M (joint M x y) = closed M (joint M u v) →
  (answer M e g x = answer M e g y ↔ answer M e g u = answer M e g v))
include mixed

theorem rel_on {x y : Vec M} {p q : P} (hx : Legal M x) (hy : Legal M y)
    (h : closed M (joint M x y) = IU321.shape (IU321.joint p q)) :
    rel M e g p q ↔ answer M e g x = answer M e g y := by
  constructor
  · rintro ⟨u,v,hu,hv,k,eq⟩
    exact (mixed u v x y hu hv hx hy (k.trans h.symm)).mp eq
  · exact fun a => ⟨_,_,hx,hy,h,a⟩

/-- Simultaneous finite representation for three pairs is essential to
transitivity. Pairwise choices need not share any labels. -/
theorem patterns (p q : P) :
    {w | rel M e g p w} = {w | rel M e g q w} ↔ rel M e g p q := by
  have refl (z : P) : rel M e g z z := by
    obtain ⟨x,k,h⟩ := encode_family M (fun _ : Unit => z)
    exact ⟨_,_,k (),k (),h () (),rfl⟩
  constructor
  · intro h
    exact (Set.ext_iff.mp h q).mpr (refl q)
  · intro h
    ext w
    let v : Fin 3 → P := fun i => if i = 0 then p else if i = 1 then q else w
    obtain ⟨x,k,a⟩ := encode_family M v
    have j (i l) := rel_on M e g mixed (k i) (k l) (a i l)
    have eq := (j 0 1).mp h
    exact (j 0 2).trans ((iff_of_eq (congrArg (· = answer M e g (x 2)) eq)).trans (j 1 2).symm)

omit mixed in
theorem rel_shape {p q s t : P} (h : IU321.shape (IU321.joint p q) =
    IU321.shape (IU321.joint s t)) : rel M e g p q ↔ rel M e g s t := by
  unfold rel
  rw [h]

omit mixed in
theorem rel_swap (p : P) : rel M e g (flip p) p := by
  obtain ⟨t,k,h⟩ := encode M p
  let σ := Equiv.swap (0 : Fin 2) 1
  let π : J → Fin 2 := Sum.elim σ id
  have a : joint M (t ∘ σ) t = t ∘ π := funext fun z => by cases z <;> rfl
  have b : IU321.joint (flip p) p = p ∘ π := funext fun z => by cases z <;> rfl
  refine ⟨t ∘ σ,t,legal_of_rep M (p:=flip p) (fun i => k _) (pull M h σ),
    legal_of_rep M k h,?_,?_⟩
  · rw [a,b]
    exact pull M h π
  · apply congrArg (read M g)
    apply (pair_eq_iff M _ _ _ _).mpr
    exact .inr (by simp [σ])

/-- Transfer by a comparison relation on actual CE pairs. This step
requires neither a map from the external reals into the model nor an
external enumeration of the internal ones. -/
theorem classify_model :
    ∃! r : Rule, ∀ x y, Legal M x → Legal M y →
      (answer M e g x = answer M e g y ↔ actual M r (upair M x) = actual M r (upair M y)) := by
  let F (p : IU322.D) := {q | rel M e g (p.trans IU321.inclusion) q}
  have sym (p : IU322.D) : F (flip p) = F p :=
    (patterns M e g mixed _ _).mpr (rel_swap M e g (p.trans IU321.inclusion))
  have pat (p q : P) : F (p.trans padding) = F (q.trans padding) ↔ rel M e g p q := by
    apply (patterns M e g mixed (p.trans padding |>.trans IU321.inclusion)
      (q.trans padding |>.trans IU321.inclusion)).trans
    apply rel_shape
    have eq : IU321.joint ((p.trans padding).trans IU321.inclusion)
        ((q.trans padding).trans IU321.inclusion) =
        IU321.forgetX ∘ padding ∘ IU321.joint p q := funext fun i => by cases i <;> rfl
    rw [eq]
    exact padding_shapes.on_finite _
  have stable : IU321.MixedOn arity (fun _ => F) padding := by
    intro _ _ p p' q q' h
    exact (pat p q).trans ((rel_shape M e g h).trans (pat p' q').symm)
  obtain ⟨r,hr,_⟩ := classify_same_copy F padding sym stable
  have h (x y) (k : Legal M x) (l : Legal M y) :
      answer M e g x = answer M e g y ↔ actual M r (upair M x) = actual M r (upair M y) := by
    obtain ⟨p,q,a⟩ := decode_pair M k.2 l.2
    exact (rel_on M e g mixed k l a).symm.trans ((pat p q).symm.trans
      ((hr p q).trans (compare_keys M r a).symm))
  exact ⟨r,h,fun s hs => distinct_internal M
    (fun x y k l => (hs x y k l).symm.trans (h x y k l))⟩

omit mixed
variable {Γ : Type u} {A : Ctx M Γ} {f h : Γ → M.obj}

theorem subD (v : V A f) (w : V A h) :
    IU823FO.D A (fun a => M.sub (f a) (h a)) := by
  unfold Sets.sub
  apply IU823FO.D.all
  exact ((V.last _).mem v.up).imp ((V.last _).mem w.up)

theorem onD (v : V A f) (w : V A h) :
    IU823FO.D A (fun a => On M (f a) (h a) (read M (f a))) := by
  unfold On
  apply IU823FO.D.all
  apply IU823FO.D.iff ((V.last _).mem v.up)
  apply IU823FO.D.ex
  exact ((V.last _).mem w.up.up).and
    ((V.last _).up.eq ((V.last _).ord (v.up.up.rd (V.last _))))

theorem intoD (v : V A f) (w : V A h) :
    IU823FO.D A (fun a => ∀ x, M.mem x (h a) → M.mem (read M (f a) x) M.omega) := by
  apply IU823FO.D.all
  exact ((V.last _).mem w.up).imp ((v.up.rd (V.last _)).mem (V.const _))

theorem injD (v : V A f) (w : V A h) :
    IU823FO.D A (fun a => ∀ x y, M.mem x (h a) → M.mem y (h a) →
      read M (f a) x = read M (f a) y → x = y) := by
  apply IU823FO.D.all
  apply IU823FO.D.all
  exact ((V.last _).up.mem w.up.up).imp (((V.last _).mem w.up.up).imp
    (((v.up.up.rd (V.last _).up).eq (v.up.up.rd (V.last _))).imp
      ((V.last _).up.eq (V.last _))))

theorem ontoD (v : V A f) (w : V A h) :
    IU823FO.D A (fun a => ∀ n, M.mem n M.omega →
      ∃ x, M.mem x (h a) ∧ read M (f a) x = n) := by
  apply IU823FO.D.all
  apply IU823FO.D.imp ((V.last _).mem (V.const _))
  apply IU823FO.D.ex
  exact ((V.last _).mem w.up.up).and ((v.up.up.rd (V.last _)).eq (V.last _).up)

theorem repertoire : ∃ B, ∀ a, M.mem a B ↔ Small M a := by
  have h : IU823FO.D (base M) (Small M) := by
    unfold Small
    apply IU823FO.D.and (subD M (rootV M) (V.const _))
    apply IU823FO.D.ex
    exact (onD M (V.last _) (rootV M).up).and ((intoD M (V.last _) (rootV M).up).and
      (injD M (V.last _) (rootV M).up))
  obtain ⟨B,k⟩ := sep (M.power (M.power M.omega)) h
  exact ⟨B,fun a => (k a).trans ⟨And.right,fun u => ⟨(M.power_spec _ _).mpr u.1,u⟩⟩⟩

theorem infinite_repertoire : ∃ B, ∀ a, M.mem a B ↔ Large M a := by
  have h : IU823FO.D (base M) (Large M) := by
    unfold Large
    apply IU823FO.D.and (subD M (rootV M) (V.const _))
    apply IU823FO.D.ex
    exact (onD M (V.last _) (rootV M).up).and ((intoD M (V.last _) (rootV M).up).and
      ((injD M (V.last _) (rootV M).up).and (ontoD M (V.last _) (rootV M).up)))
  obtain ⟨B,k⟩ := sep (M.power (M.power M.omega)) h
  exact ⟨B,fun a => (k a).trans ⟨And.right,fun u => ⟨(M.power_spec _ _).mpr u.1,u⟩⟩⟩

def hat := (repertoire M).choose
def space := (infinite_repertoire M).choose
theorem mem_hat (a) : M.mem a (hat M) ↔ Small M a := (repertoire M).choose_spec a
theorem mem_space (a) : M.mem a (space M) ↔ Large M a := (infinite_repertoire M).choose_spec a

def onPair (p : M.obj) := pick M.empty fun q => ∀ w, M.mem w q ↔
    ∃ x, M.mem x p ∧ w = read M e x

theorem onPairV (v : V A f) : V A (fun a => onPair M e (f a)) := by
  apply V.pick (r:=fun a q => ∀ w, M.mem w q ↔ ∃ x, M.mem x (f a) ∧ w = read M e x)
    (V.const _)
  apply IU823FO.D.all
  apply IU823FO.D.iff ((V.last _).mem (V.last _).up)
  apply IU823FO.D.ex
  exact ((V.last _).mem v.up.up.up).and ((V.last _).up.eq ((V.const e).rd (V.last _)))

theorem onPair_eq (x : Vec M) : onPair M e (upair M x) = imagePair M e x := by
  have h (w) : M.mem w (imagePair M e x) ↔ ∃ a, M.mem a (upair M x) ∧ w = read M e a := by
    simp only [imagePair,upair,M.pair_spec,comp_apply]
    grind
  exact pick_spec h (fun _ k => M.ext _ _ fun w => (k w).trans (h w).symm)

theorem literal (p : M.obj) : M.mem p (pairs M (hat M)) ↔
    ∃ x, Legal M x ∧ p = upair M x := by
  rw [mem_pairs]
  simp only [mem_hat]
  constructor
  · rintro ⟨a,b,ha,hb,ne,rfl⟩
    let x : Vec M := fun i => if i = 0 then a else b
    exact ⟨x,⟨fun i => by unfold x; split <;> assumption,ne⟩,rfl⟩
  · rintro ⟨x,hx,rfl⟩
    exact ⟨_,_,hx.1 0,hx.1 1,hx.2,rfl⟩

include mixed in
theorem classify_literal :
    ∃! r : Rule, ∀ p q, M.mem p (pairs M (hat M)) → M.mem q (pairs M (hat M)) →
      (read M g (onPair M e p) = read M g (onPair M e q) ↔ actual M r p = actual M r q) := by
  obtain ⟨r,h,k⟩ := classify_model M e g mixed
  refine ⟨r,?_,fun s hs => k s ?_⟩
  · intro p q hp hq
    obtain ⟨x,hx,rfl⟩ := (literal M p).mp hp
    obtain ⟨y,hy,rfl⟩ := (literal M q).mp hq
    rw [onPair_eq,onPair_eq]
    exact h x y hx hy
  · intro x y hx hy
    simpa only [onPair_eq,answer] using hs _ _ ((literal M _).mpr ⟨x,hx,rfl⟩)
      ((literal M _).mpr ⟨y,hy,rfl⟩)
