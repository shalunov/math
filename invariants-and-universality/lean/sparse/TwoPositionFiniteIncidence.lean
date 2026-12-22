module
public import InvariantsAndUniversality.Universality.RootValency.RootDecoder

@[expose] public section
open scoped Cardinal
universe u

namespace IU.Root.TwoPosition.FiniteIncidence
noncomputable section

variable {U : Type u}

/-- The retained original positions may be a proper subset of the raw host.
A marker carries either an incidence number or the infinite-end blank.
Coding points and invalid original labels are not marker points. -/
structure Format (H : SimpleGraph U) where
  original : Set U
  label : original → Cardinal.{u}
  pin : Option ℕ → Set U
  pin_disjoint : ∀ {a b x}, x ∈ pin a → x ∈ pin b → a = b
  pin_not_orig : ∀ {a x}, x ∈ pin a → x ∉ original
  pin_valency : ∀ {a x}, x ∈ pin a → valency H x ≤ 2
  finiteRaw : ∀ x, label x < ℵ₀ → valency H x.val ≤ label x + label x
  infiniteRaw : ∀ x, ℵ₀ ≤ label x → valency H x.val ≤ label x

namespace Format

variable {H : SimpleGraph U} (F : Format H)
abbrev Position := F.original

def NeedsPath (x y : F.Position) := F.label x < ℵ₀ ∨ F.label y < ℵ₀

def ValidEnd (x : F.Position) : Option ℕ → Prop
  | none => ℵ₀ ≤ F.label x
  | some n => F.label x < ℵ₀ ∧ (n : Cardinal.{u}) < F.label x

structure Link (x y : F.Position) where
  a : U
  b : U
  m : Option ℕ
  n : Option ℕ
  ma : a ∈ F.pin m
  nb : b ∈ F.pin n
  mx : F.ValidEnd x m
  ny : F.ValidEnd y n
  xa : H.Adj x.val a
  ab : H.Adj a b
  by' : H.Adj b y.val

def Link.reverse {x y : F.Position} (p : Link F x y) : Link F y x :=
  ⟨p.b,p.a,p.n,p.m,p.nb,p.ma,p.ny,p.mx,p.by'.symm,p.ab.symm,p.xa.symm⟩

@[simp] theorem Link.reverse_reverse {x y : F.Position} (p : Link F x y) :
    p.reverse.reverse = p := by cases p; rfl

theorem Link.ext_nodes {x y : F.Position} (p q : Link F x y)
    (ha : p.a = q.a) (hb : p.b = q.b) : p = q := by
  cases p with
  | mk a b m n h₁ h₂ h₃ h₄ h₅ h₆ h₇ =>
    cases q with
    | mk a' b' m' n' h₁' h₂' h₃' h₄' h₅' h₆' h₇' =>
      change a = a' at ha
      change b = b' at hb
      subst a' b'
      have hm := F.pin_disjoint h₁ h₁'
      have hn := F.pin_disjoint h₂ h₂'
      subst m' n'
      rfl

def linkEquiv (x y : F.Position) : Link F x y ≃ Link F y x :=
  ⟨Link.reverse F,Link.reverse F,Link.reverse_reverse F,Link.reverse_reverse F⟩

def Decodable (x y : F.Position) : Prop :=
  H.Adj x.val y.val ∧ (F.NeedsPath x y → Nonempty (Unique (Link F x y)))

theorem decodable_symm {x y : F.Position} (h : F.Decodable x y) : F.Decodable y x := by
  refine ⟨h.1.symm,fun hp => ?_⟩
  obtain ⟨⟨⟨p⟩,hu⟩⟩ := h.2 hp.symm
  exact ⟨⟨⟨p.reverse⟩,fun q => by simpa using congrArg (Link.reverse F) (hu q.reverse)⟩⟩

def pathOf {x y : F.Position} (h : F.Decodable x y) (hp : F.NeedsPath x y) : Link F x y :=
  (Classical.choice (h.2 hp)).default

theorem pathOf_eq {x y : F.Position} (h : F.Decodable x y) (hp : F.NeedsPath x y)
    (p : Link F x y) : F.pathOf h hp = p :=
  ((Classical.choice (h.2 hp)).uniq p).symm

def slotOf {x y : F.Position} (h : F.Decodable x y) (hx : F.label x < ℵ₀) : ℕ :=
  (F.pathOf h (.inl hx)).m.getD 0

theorem slotOf_lt {x y : F.Position} (h : F.Decodable x y) (hx : F.label x < ℵ₀) :
    (F.slotOf h hx : Cardinal.{u}) < F.label x := by
  generalize hp : F.pathOf h (.inl hx) = p
  have hv := p.mx
  unfold slotOf
  rw [hp]
  cases hm : p.m with
  | none => rw [hm] at hv; exact (hv.not_gt hx).elim
  | some n => rw [hm] at hv; exact hv.2

def Clean (x y : F.Position) (h : F.Decodable x y) : Prop :=
  ∀ hx : F.label x < ℵ₀, ∀ z, ∀ hz : F.Decodable x z,
    F.slotOf h hx = F.slotOf hz hx → z = y

def decoded : SimpleGraph F.Position where
  Adj x y := ∃ h : F.Decodable x y, F.Clean x y h ∧ F.Clean y x (F.decodable_symm h)
  symm.symm := fun _ _ ⟨h,hx,hy⟩ => ⟨F.decodable_symm h,hy,hx⟩
  loopless.irrefl := fun _ ⟨h,_⟩ => h.1.ne rfl

def slot (x y : F.Position) : ℕ := by
  classical
  exact if h : F.Decodable x y then
    if hx : F.label x < ℵ₀ then F.slotOf h hx else 0
  else 0

theorem slot_of {x y : F.Position} (h : F.Decodable x y) (hx : F.label x < ℵ₀) :
    F.slot x y = F.slotOf h hx := by simp [slot,h,hx]

theorem slot_unique {x y z : F.Position} (hx : F.label x < ℵ₀)
    (hxy : F.decoded.Adj x y) (hxz : F.decoded.Adj x z) (h : F.slot x y = F.slot x z) : y = z := by
  obtain ⟨hy,hh,_⟩ := hxy
  obtain ⟨hz,_,_⟩ := hxz
  exact (hh hx z hz ((F.slot_of hy hx).symm.trans (h.trans (F.slot_of hz hx)))).symm

theorem decoded_valency (x : F.Position) : valency F.decoded x ≤ F.label x := by
  by_cases h : F.label x < ℵ₀
  · obtain ⟨n,hn⟩ := Cardinal.lt_aleph0.mp h
    let f (y : F.decoded.neighborSet x) : ULift.{u} (Fin n) := ⟨⟨F.slot x y.val,by
      obtain ⟨hy,_,_⟩ := y.property
      have hh : (F.slot x y.val : Cardinal.{u}) < F.label x :=
        (F.slot_of hy h).symm ▸ F.slotOf_lt hy h
      rw [hn] at hh
      exact_mod_cast hh⟩⟩
    have hf : Function.Injective f :=
      fun y z hz => Subtype.ext (F.slot_unique h y.property z.property (congrArg (fun z : ULift.{u} (Fin n) => z.down.val) hz))
    exact (Cardinal.mk_le_of_injective hf).trans_eq (by simpa using hn.symm)
  · let f (y : F.decoded.neighborSet x) : H.neighborSet x.val := ⟨y.val.val,y.property.choose.1⟩
    have hf : Function.Injective f := fun y z hz => Subtype.ext (Subtype.ext (congrArg (fun z : H.neighborSet x.val => z.val) hz))
    exact (Cardinal.mk_le_of_injective hf).trans (F.infiniteRaw x (le_of_not_gt h))

theorem saturate_finite {A B : Type u} (e : A ↪ B)
    (hCard : Cardinal.mk B ≤ Cardinal.mk A) (hFin : Cardinal.mk A < ℵ₀) :
    Function.Surjective e := by
  let _ : Finite B := Cardinal.mk_lt_aleph0_iff.mp (hCard.trans_lt hFin)
  exact (e.injective.bijective_of_nat_card_le (by
    have h := Cardinal.toNat_le_toNat hCard hFin
    exact h)).2

theorem star_two {v x y : U} (hxy : x ≠ y) (hx : H.Adj v x) (hy : H.Adj v y)
    (hv : valency H v ≤ 2) {z : U} (hz : H.Adj v z) : z = x ∨ z = y := by
  let e : ULift.{u} Bool ↪ H.neighborSet v :=
    ⟨fun w => if w.down then ⟨x,hx⟩ else ⟨y,hy⟩,by
      rintro ⟨(_|_)⟩ ⟨(_|_)⟩ he
      · rfl
      · exact (hxy (congrArg Subtype.val he).symm).elim
      · exact (hxy (congrArg Subtype.val he)).elim
      · rfl⟩
  obtain ⟨⟨(_|_)⟩,h⟩ := saturate_finite e (by simpa [valency] using hv) (by simp) ⟨z,hz⟩
  · exact Or.inr (congrArg Subtype.val h).symm
  · exact Or.inl (congrArg Subtype.val h).symm

theorem Link.forced_suffix {x y z : F.Position} (p : Link F x y) (q : Link F x z)
    (ha : q.a = p.a) : q.b = p.b ∧ z = y := by
  have hxB : x.val ≠ p.b := fun h => F.pin_not_orig p.nb (h ▸ x.property)
  have haB : p.a ≠ y.val := fun h => F.pin_not_orig p.ma (h.symm ▸ y.property)
  have hB : q.b = p.b := (star_two hxB p.xa.symm p.ab (F.pin_valency p.ma)
    (ha ▸ q.ab)).resolve_left (fun h => F.pin_not_orig q.nb (h.symm ▸ x.property))
  have hY : z.val = y.val := (star_two haB p.ab.symm p.by' (F.pin_valency p.nb)
    (hB ▸ q.by')).resolve_left (fun h => F.pin_not_orig p.ma (h ▸ z.property))
  exact ⟨hB,Subtype.ext hY⟩

variable {X : Type u} {G : SimpleGraph X}

/-- The raw host embedding sends every numbered true incidence to its
private three-edge path. At finite originals the old-star and path
entries exhaust the raw star by the proved finite saturation lemma, not by valency preservation of the raw host map. -/
structure Realization (G : SimpleGraph X) where
  pos : X ↪ F.Position
  direct : ∀ x y, H.Adj (pos x).val (pos y).val ↔ G.Adj x y
  paths : ∀ ⦃x y⦄, G.Adj x y → F.NeedsPath (pos x) (pos y) → F.Link (pos x) (pos y)

  finiteExact : ∀ x, F.label (pos x) < ℵ₀ → valency G x = F.label (pos x)

  numbering : ∀ ⦃x y z⦄ (hx : F.label (pos x) < ℵ₀) (hy : G.Adj x y) (hz : G.Adj x z),
    (paths hy (.inl hx)).m.getD 0 = (paths hz (.inl hx)).m.getD 0 → y = z


variable (P : F.Realization G)

def Realization.rawStar (x : X) (hx : F.label (P.pos x) < ℵ₀) :
    (G.neighborSet x ⊕ G.neighborSet x) ↪ H.neighborSet (P.pos x).val where
  toFun := Sum.elim (fun y => ⟨(P.pos y.val).val,(P.direct x y.val).mpr y.property⟩)
    (fun y => ⟨(P.paths y.property (.inl hx)).a,(P.paths y.property (.inl hx)).xa⟩)
  inj' := by
    rintro (y|y) (z|z) h
    · exact congrArg Sum.inl (Subtype.ext (P.pos.injective (Subtype.ext (congrArg (fun v : H.neighborSet (P.pos x).val => v.val) h))))
    · have he : (P.pos y.val).val = (P.paths z.property (.inl hx)).a := congrArg Subtype.val h
      exact (F.pin_not_orig (P.paths z.property (.inl hx)).ma (he ▸ (P.pos y.val).property)).elim
    · have he : (P.paths y.property (.inl hx)).a = (P.pos z.val).val := congrArg Subtype.val h
      exact (F.pin_not_orig (P.paths y.property (.inl hx)).ma (he.symm ▸ (P.pos z.val).property)).elim
    · have he : (P.paths y.property (.inl hx)).a = (P.paths z.property (.inl hx)).a := congrArg Subtype.val h
      have hyz := ((P.paths z.property (.inl hx)).forced_suffix F (P.paths y.property (.inl hx)) he).2
      exact congrArg Sum.inr (Subtype.ext (P.pos.injective hyz))


theorem Realization.full {x : X} {z : U} (hx : F.label (P.pos x) < ℵ₀)
    (ha : H.Adj (P.pos x).val z) :
    ∃ y, ∃ h : G.Adj x y, z = (P.pos y).val ∨ z = (P.paths h (.inl hx)).a := by
  have hE : Cardinal.mk (G.neighborSet x ⊕ G.neighborSet x) = F.label (P.pos x) + F.label (P.pos x) := by
    simp only [Cardinal.mk_sum,Cardinal.lift_id]
    exact congrArg₂ (fun a b : Cardinal.{u} => a + b) (P.finiteExact x hx) (P.finiteExact x hx)
  have hlt : Cardinal.mk (G.neighborSet x ⊕ G.neighborSet x) < ℵ₀ := by
    rw [hE]
    exact Cardinal.add_lt_aleph0 hx hx
  obtain ⟨(y|y),h⟩ := saturate_finite (P.rawStar F x hx)
    (hE ▸ F.finiteRaw (P.pos x) hx) hlt ⟨z,ha⟩
  · exact ⟨y.val,y.property,Or.inl (congrArg Subtype.val h).symm⟩
  · exact ⟨y.val,y.property,Or.inr (congrArg Subtype.val h).symm⟩

theorem true_link_endpoint
 {x : X} {z : F.Position} (hx : F.label (P.pos x) < ℵ₀)
    (q : F.Link (P.pos x) z) :
    ∃ y, ∃ h : G.Adj x y, q.a = (P.paths h (.inl hx)).a ∧ q.b = (P.paths h (.inl hx)).b ∧ z = P.pos y := by
  obtain ⟨y,hy,hw | hw⟩ := P.full F hx q.xa
  · exact (F.pin_not_orig q.ma (hw.symm ▸ (P.pos y).property)).elim
  · have hh := (P.paths hy (.inl hx)).forced_suffix F q hw
    exact ⟨y,hy,hw,hh⟩

theorem true_path_unique {x y : X} (h : G.Adj x y) (hp : F.NeedsPath (P.pos x) (P.pos y)) :
    ∀ q : F.Link (P.pos x) (P.pos y), q = P.paths h hp := by
  have hFirst {x y : X} (k : G.Adj x y) (hx : F.label (P.pos x) < ℵ₀)
      (q : F.Link (P.pos x) (P.pos y)) :
      q = P.paths k (.inl hx) := by
    obtain ⟨z,hz,ha,hb,he⟩ := F.true_link_endpoint P hx q
    have hyz : y = z := P.pos.injective he
    subst z
    exact q.ext_nodes F _ ha hb
  intro q
  rcases hp with hx | hy
  · exact hFirst h hx q
  · have he := (hFirst h.symm hy q.reverse).trans (hFirst h.symm hy (P.paths h (.inr hy)).reverse).symm
    simpa using congrArg (Link.reverse F) he

theorem true_decodable {x y : X} (h : G.Adj x y) : F.Decodable (P.pos x) (P.pos y) :=
  ⟨(P.direct x y).mpr h,fun hp => ⟨⟨⟨P.paths h hp⟩,F.true_path_unique P h hp⟩⟩⟩

theorem true_clean {x y : X} (h : G.Adj x y) (ho : F.Decodable (P.pos x) (P.pos y)) :
    F.Clean (P.pos x) (P.pos y) ho := by
  intro hx z hz hs
  let q := F.pathOf hz (.inl hx)
  obtain ⟨w,hw,ha,_,he⟩ := F.true_link_endpoint P hx q
  have hMark : q.m = (P.paths hw (.inl hx)).m :=
    F.pin_disjoint q.ma (ha.symm ▸ (P.paths hw (.inl hx)).ma)
  have h₁ : F.slotOf ho hx = (P.paths h (.inl hx)).m.getD 0 := by
    unfold slotOf
    exact congrArg (fun q : F.Link (P.pos x) (P.pos y) => q.m.getD 0)
      (F.pathOf_eq ho (.inl hx) (P.paths h (.inl hx)))
  have h₂ : F.slotOf hz hx = (P.paths hw (.inl hx)).m.getD 0 := congrArg (fun m => m.getD 0) hMark
  exact he.trans (congrArg P.pos (P.numbering hx hw h (h₂.symm.trans (hs.symm.trans h₁))))

theorem true_adj_iff (x y : X) : F.decoded.Adj (P.pos x) (P.pos y) ↔ G.Adj x y := by
  constructor
  · exact fun ⟨h,_⟩ => (P.direct x y).mp h.1
  · intro h
    let hd := F.true_decodable P h
    exact ⟨hd,F.true_clean P h hd,F.true_clean P h.symm (F.decodable_symm hd)⟩

def fromRealization : G ↪g F.decoded :=
  ⟨P.pos,F.true_adj_iff P ..⟩

theorem true_slot {x y : X} (h : G.Adj x y) (hx : F.label (P.pos x) < ℵ₀) :
    F.slot (P.pos x) (P.pos y) = (P.paths h (.inl hx)).m.getD 0 := by
  let hd := F.true_decodable P h
  rw [F.slot_of hd hx]
  exact congrArg (fun q : F.Link (P.pos x) (P.pos y) => q.m.getD 0)
    (F.pathOf_eq hd (.inl hx) (P.paths h (.inl hx)))

#print axioms decoded_valency
#print axioms true_adj_iff
#print axioms true_slot

end Format

namespace Encoder
variable {X K : Type u} (G : SimpleGraph X) (d : X → Cardinal.{u}) (bits : X → K → Prop)

structure Arc where
  x : X
  y : X
  adj : G.Adj x y
  need : d x < ℵ₀ ∨ d y < ℵ₀

def Arc.rev (e : Arc G d) : Arc G d := ⟨e.y,e.x,e.adj.symm,e.need.symm⟩

theorem Arc.ext_ends {e f : Arc G d} (hx : e.x = f.x) (hy : e.y = f.y) : e = f := by
  cases e; cases f; congr

theorem Arc.rev_ne (e : Arc G d) : e.rev ≠ e := fun h => e.adj.ne (congrArg Arc.x h).symm

abbrev Encoded := X ⊕ ((Arc G d) ⊕ K)

def adj : Encoded (K := K) G d → Encoded (K := K) G d → Prop
  | .inl x,.inl y => G.Adj x y
  | .inl x,.inr (.inl e) | .inr (.inl e),.inl x => x = e.x
  | .inr (.inl e),.inr (.inl f) => e.rev = f
  | .inl x,.inr (.inr k) | .inr (.inr k),.inl x => bits x k
  | _,_ => False

def graph : SimpleGraph (Encoded (K := K) G d) where
  Adj := adj G d bits
  symm.symm := by
    rintro (x|(e|k)) (y|(f|l)) h <;> try exact h
    · exact (show G.Adj x y from h).symm
    · exact (show e = f.rev from congrArg (Arc.rev G d) h).symm
  loopless.irrefl := by
    rintro (x|(e|k)) h
    · exact (show G.Adj x x from h).ne rfl
    · exact Arc.rev_ne G d e h
    · exact h

def node (x : X) : Encoded (K := K) G d := .inl x
def pin (e : Arc G d) : Encoded (K := K) G d := .inr (.inl e)
def bit (k : K) : Encoded (K := K) G d := .inr (.inr k)

def rawLabel (b : Cardinal.{u}) : Encoded (K := K) G d → Cardinal.{u} :=
  fun z =>
    match z with
    | .inl x => if d x < ℵ₀ then d x + d x else d x
    | .inr (.inl _) => 2
    | .inr (.inr _) => b

theorem orig_raw_bits (x : X) (k : K) : (graph G d bits).Adj (node G d x) (bit G d k) ↔ bits x k :=
  Iff.rfl

def orient (e : Arc G d) : (graph G d bits).neighborSet (pin G d e) ↪ ULift.{u} Bool := by
  refine ⟨fun z => ⟨match z.val with | .inl _ => false | .inr _ => true⟩,?_⟩
  rintro ⟨(x|(a|k)),hx⟩ ⟨(y|(b|l)),hy⟩ h
  all_goals try exact (show False from hx).elim
  all_goals try exact (show False from hy).elim
  · exact Subtype.ext (congrArg Sum.inl ((show x = e.x from hx).trans (show y = e.x from hy).symm))
  · cases h
  · cases h
  · exact Subtype.ext (congrArg (fun v => Sum.inr (Sum.inl v)) ((show e.rev = a from hx).symm.trans hy))

theorem pin_le_two (e : Arc G d) : valency (graph G d bits) (pin G d e) ≤ 2 :=
  (Cardinal.mk_le_of_injective (orient G d bits e).injective).trans_eq (by simp)

def starIn (x : X) :
    (graph G d bits).neighborSet (node G d x) ↪
      ((G.neighborSet x ⊕ G.neighborSet x) ⊕ {k : K // bits x k}) where
  toFun z :=
    match z with
    | ⟨.inl y,h⟩ => .inl (.inl ⟨y,h⟩)
    | ⟨.inr (.inl e),h⟩ => .inl (.inr ⟨e.y,(show x = e.x from h).symm ▸ e.adj⟩)
    | ⟨.inr (.inr k),h⟩ => .inr ⟨k,h⟩
  inj' := by
    rintro ⟨(y|(e|k)),hy⟩ ⟨(z|(f|l)),hz⟩ h
    · exact Subtype.ext (congrArg Sum.inl (congrArg Subtype.val (Sum.inl.inj (Sum.inl.inj h))))
    · exact (Sum.inl_ne_inr (Sum.inl.inj h)).elim
    · exact (Sum.inl_ne_inr h).elim
    · exact (Sum.inr_ne_inl (Sum.inl.inj h)).elim
    · exact Subtype.ext (congrArg (fun a => Sum.inr (Sum.inl a)) (Arc.ext_ends G d
        ((show x = e.x from hy).symm.trans hz) (congrArg Subtype.val (Sum.inr.inj (Sum.inl.inj h)))))
    · exact (Sum.inl_ne_inr h).elim
    · exact (Sum.inr_ne_inl h).elim
    · exact (Sum.inr_ne_inl h).elim
    · exact Subtype.ext (congrArg (fun a => Sum.inr (Sum.inr a)) (congrArg Subtype.val (Sum.inr.inj h)))

theorem orig_budget (x : X) (h : valency G x ≤ d x)
    (hf : d x < ℵ₀ → ∀ k, ¬ bits x k)
    (hi : ℵ₀ ≤ d x → Cardinal.mk {k : K // bits x k} ≤ d x) :
    valency (graph G d bits) (node G d x) ≤ if d x < ℵ₀ then d x + d x else d x := by
  apply (Cardinal.mk_le_of_injective (starIn G d bits x).injective).trans
  simp only [Cardinal.mk_sum,Cardinal.lift_id]
  split
  · rename_i hx
    have hB : Cardinal.mk {k : K // bits x k} = 0 :=
      Cardinal.mk_eq_zero_iff.mpr ⟨fun k => hf hx k.val k.property⟩
    rw [hB,add_zero]
    exact add_le_add h h
  · rename_i hx
    have hi' := le_of_not_gt hx
    exact ((add_le_add (add_le_add h h) (hi hi')).trans_eq
      (by rw [Cardinal.add_eq_self hi',Cardinal.add_eq_self hi']))

theorem bit_budget (k : K) :
    valency (graph G d bits) (bit G d k) ≤ Cardinal.mk {x : X // bits x k} := by
  let f : (graph G d bits).neighborSet (bit G d k) ↪ {x : X // bits x k} :=
    ⟨fun z => match z with
      | ⟨.inl x,h⟩ => ⟨x,h⟩
      | ⟨.inr (.inl _),h⟩ => False.elim h
      | ⟨.inr (.inr _),h⟩ => False.elim h,by
        rintro ⟨(x|(e|k')),hx⟩ ⟨(y|(f|l)),hy⟩ h
        all_goals try exact (show False from hx).elim
        all_goals try exact (show False from hy).elim
        exact Subtype.ext (congrArg Sum.inl (congrArg Subtype.val h))⟩
  exact Cardinal.mk_le_of_injective f.injective

end Encoder

inductive Role (R : Type u) where
  | original : R → Role R
  | pin : Option ℕ → Role R
  | coding : Role R

def raised (r : Cardinal.{u}) : Cardinal.{u} := if r < ℵ₀ then r+r else r

theorem raised_injective : Function.Injective (raised : Cardinal.{u} → Cardinal.{u}) := by
  intro x y he
  by_cases hx : x < ℵ₀ <;> by_cases hy : y < ℵ₀
  · simp only [raised,hx,hy,ite_true] at he
    have hh := congrArg Cardinal.toNat he
    rw [Cardinal.toNat_add hx hx,Cardinal.toNat_add hy hy] at hh
    have hn : x.toNat = y.toNat := by omega
    exact (Cardinal.cast_toNat_of_lt_aleph0 hx).symm.trans
      ((congrArg (fun n : ℕ => (n : Cardinal.{u})) hn).trans (Cardinal.cast_toNat_of_lt_aleph0 hy))
  · simp only [raised,hx,hy,ite_true,ite_false] at he
    exact (hy (he ▸ Cardinal.add_lt_aleph0 hx hx)).elim
  · simp only [raised,hx,hy,ite_true,ite_false] at he
    exact (hx (he.symm ▸ Cardinal.add_lt_aleph0 hy hy)).elim
  · simpa only [raised,hx,hy,ite_false] using he

namespace Host
variable {W R : Type u} (H : SimpleGraph W) (lab : W → Cardinal.{u}) (c : W → Role R)

def originals : Set W := {w | (∃ r, c w = Role.original r) ∧ ∃ s, raised s = lab w}
def pins (m : Option ℕ) : Set W := {w | c w = Role.pin m ∧ lab w = 2}
def decodedLabel (x : originals lab c) : Cardinal.{u} := x.property.2.choose

theorem decodedLabel_eq {x : originals lab c} {d : Cardinal.{u}} (h : raised d = lab x.val) :
    decodedLabel lab c x = d := raised_injective (x.property.2.choose_spec.trans h.symm)

def format (h : ∀ w, valency H w ≤ lab w) : Format H where
  original := originals lab c
  label := decodedLabel lab c
  pin := pins lab c
  pin_disjoint := fun ha hb => Role.pin.inj (ha.1.symm.trans hb.1)
  pin_not_orig := by
    rintro a x ha ⟨⟨r,hr⟩,_⟩
    have hh : Role.pin a = Role.original r := ha.1.symm.trans hr
    cases hh
  pin_valency := fun {_ x} hx => (h x).trans_eq hx.2
  finiteRaw := fun x hx => (h x.val).trans_eq
    (x.property.2.choose_spec.symm.trans (ite_eq_left hx))
  infiniteRaw := fun x hx => (h x.val).trans_eq
    (x.property.2.choose_spec.symm.trans (ite_eq_right hx.not_gt))

end Host

namespace Encoder
variable {X K R : Type u} (G : SimpleGraph X) (d : X → Cardinal.{u}) (bits : X → K → Prop)

structure Numbered where
  tag : ∀ x, G.neighborSet x → Option ℕ
  finiteTag : ∀ x y, d x < ℵ₀ → ∃ n : ℕ, tag x y = some n ∧ (n : Cardinal.{u}) < d x
  infiniteTag : ∀ x y, ℵ₀ ≤ d x → tag x y = none
  tagInj : ∀ x, d x < ℵ₀ → Function.Injective (fun y => (tag x y).getD 0)

def number (h : ∀ x, valency G x ≤ d x) : Numbered G d := by
  classical
  let n (x : X) := (d x).toNat
  have he (x : X) (hf : d x < ℵ₀) : Cardinal.mk (ULift.{u} (Fin (n x))) = d x := by
    simp only [Cardinal.mk_uLift,Cardinal.mk_fin,Cardinal.lift_natCast,n]
    exact Cardinal.cast_toNat_of_lt_aleph0 hf
  let f (x : X) (hf : d x < ℵ₀) : G.neighborSet x ↪ ULift.{u} (Fin (n x)) :=
    Classical.choice ((Cardinal.le_def _ _).mp ((h x).trans_eq (he x hf).symm))
  let m (x : X) (y : G.neighborSet x) : Option ℕ := if hf : d x < ℵ₀ then some (f x hf y).down.val else none
  refine ⟨m,?_,?_,?_⟩
  · intro x y hf
    refine ⟨(f x hf y).down.val,by simp [m,hf],?_⟩
    exact (show ((f x hf y).down.val : Cardinal.{u}) < ↑(n x) from by exact_mod_cast
      (f x hf y).down.isLt).trans_eq (Cardinal.cast_toNat_of_lt_aleph0 hf)
  · intro x y hi
    simp [m,hi.not_gt]
  · intro x hf y z he'
    apply (f x hf).injective
    apply ULift.ext
    apply Fin.ext
    simpa only [m,dite_eq_left hf,Option.getD_some] using he'

def colors (N : Numbered G d) (c : X → R) : Encoded (K := K) G d → Role R
  | .inl x => Role.original (c x)
  | .inr (.inl e) => Role.pin (N.tag e.x ⟨e.y,e.adj⟩)
  | .inr (.inr _) => Role.coding

theorem encoded_card {t : Cardinal.{u}} (ht : ℵ₀ ≤ t) (hX : Cardinal.mk X ≤ t)
    (hK : Cardinal.mk K ≤ t) : Cardinal.mk (Encoded (K := K) G d) ≤ t := by
  let f : Arc G d ↪ X × X := ⟨fun e => (e.x,e.y),fun _ _ h =>
    Arc.ext_ends G d (congrArg Prod.fst h) (congrArg Prod.snd h)⟩
  have hE : Cardinal.mk (Arc G d) ≤ t := by
    apply (Cardinal.mk_le_of_injective f.injective).trans
    simp only [Cardinal.mk_prod,Cardinal.lift_id]
    exact (mul_le_mul' hX hX).trans_eq (Cardinal.mul_eq_self ht)
  simp only [Encoded,Cardinal.mk_sum,Cardinal.lift_id]
  exact Cardinal.add_le_of_le ht hX (Cardinal.add_le_of_le ht hE hK)

theorem raw_bound (b : Cardinal.{u}) (hD : ∀ x, valency G x ≤ d x)
    (hf : ∀ x, d x < ℵ₀ → ∀ k, ¬ bits x k)
    (hi : ∀ x, ℵ₀ ≤ d x → Cardinal.mk {k : K // bits x k} ≤ d x)
    (hb : ∀ k, Cardinal.mk {x : X // bits x k} ≤ b) (p : Encoded (K := K) G d) :
    valency (graph G d bits) p ≤ rawLabel (K := K) G d b p := by
  rcases p with (x|(e|k))
  · exact orig_budget G d bits x (hD x) (hf x) (hi x)
  · exact pin_le_two G d bits e
  · exact (bit_budget G d bits k).trans (hb k)

section DecodeCode
variable {W : Type u} (N : Numbered G d) (c : X → R) (b : Cardinal.{u})
  (H : SimpleGraph W) (l : W → Cardinal.{u}) (r : W → Role R)
  (hH : ∀ w, valency H w ≤ l w) (f : graph G d bits ↪g H)
  (fl : ∀ x, l (f x) = rawLabel G d b x) (fr : ∀ x, r (f x) = colors G d N c x)

include fr fl in
def oldPosition (x : X) : (Host.format H l r hH).Position :=
  ⟨f (node G d x),⟨⟨c x,fr _⟩,(⟨d x,(fl (node G d x)).symm⟩)⟩⟩

theorem oldPosition_label (x : X) :
    (Host.format H l r hH).label (oldPosition G d bits N c b H l r hH f fl fr x) = d x :=
  Host.decodedLabel_eq l r (fl (node G d x)).symm

include fr fl in
def codedLink {x y : X} (hxy : G.Adj x y) (hd : d x < ℵ₀ ∨ d y < ℵ₀) :
    (Host.format H l r hH).Link (oldPosition G d bits N c b H l r hH f fl fr x)
      (oldPosition G d bits N c b H l r hH f fl fr y) := by
  let E : Arc G d := ⟨x,y,hxy,hd⟩
  refine ⟨f (pin G d E),f (pin G d E.rev),N.tag x ⟨y,hxy⟩,N.tag y ⟨x,hxy.symm⟩,
    ⟨fr _,fl _⟩,⟨fr _,fl _⟩,?_,?_,
    f.toHom.map_adj (show (graph G d bits).Adj (node G d x) (pin G d E) from rfl),
    f.toHom.map_adj (show (graph G d bits).Adj (pin G d E) (pin G d E.rev) from rfl),
    f.toHom.map_adj (show (graph G d bits).Adj (pin G d E.rev) (node G d y) from rfl)⟩
  · generalize hp : oldPosition G d bits N c b H l r hH f fl fr x = p
    have he : (Host.format H l r hH).label p = d x :=
      hp ▸ oldPosition_label G d bits N c b H l r hH f fl fr x
    by_cases h : d x < ℵ₀
    · obtain ⟨n,hn,hn'⟩ := N.finiteTag x ⟨y,hxy⟩ h
      rw [hn]
      exact ⟨he.trans_lt h,hn'.trans_eq he.symm⟩
    · rw [N.infiniteTag x ⟨y,hxy⟩ (le_of_not_gt h)]
      exact (le_of_not_gt h).trans_eq he.symm
  · generalize hp : oldPosition G d bits N c b H l r hH f fl fr y = p
    have he : (Host.format H l r hH).label p = d y :=
      hp ▸ oldPosition_label G d bits N c b H l r hH f fl fr y
    by_cases h : d y < ℵ₀
    · obtain ⟨n,hn,hn'⟩ := N.finiteTag y ⟨x,hxy.symm⟩ h
      rw [hn]
      exact ⟨he.trans_lt h,hn'.trans_eq he.symm⟩
    · rw [N.infiniteTag y ⟨x,hxy.symm⟩ (le_of_not_gt h)]
      exact (le_of_not_gt h).trans_eq he.symm

/-- Consequently an arbitrary induced, color-and-label preserving embedding
of the raw request yields an induced embedding of its original graph
in the actual decoded graph, with the fixed guest numbering. -/
def realization (hf : ∀ x, d x < ℵ₀ → valency G x = d x) :
    (Host.format H l r hH).Realization G := by
  let p := oldPosition G d bits N c b H l r hH f fl fr
  have he (x : X) : (Host.format H l r hH).label (p x) = d x :=
    oldPosition_label G d bits N c b H l r hH f fl fr x
  let paths : ∀ ⦃x y⦄, G.Adj x y → (Host.format H l r hH).NeedsPath (p x) (p y) →
      (Host.format H l r hH).Link (p x) (p y) :=
    fun x y hxy hneed => codedLink G d bits N c b H l r hH f fl fr hxy
      (hneed.imp (fun hx => (he x).symm.trans_lt hx) (fun hy => (he y).symm.trans_lt hy))
  refine ⟨⟨p,fun x y hh => Sum.inl.inj (f.injective (congrArg Subtype.val hh))⟩,
    fun x y => f.map_adj_iff,paths,
    fun x h => (hf x ((he x).symm.trans_lt h)).trans (he x).symm,?_⟩
  intro x y z hx hy hz h
  exact congrArg Subtype.val (N.tagInj x ((he x).symm.trans_lt hx)
    (show (N.tag x ⟨y,hy⟩).getD 0 = (N.tag x ⟨z,hz⟩).getD 0 from h))

end DecodeCode

section NumberTransport
variable {Y X : Type u} {F : SimpleGraph X} {G : SimpleGraph Y}
  {e : F ↪g G} {d : Y → Cardinal.{u}} (N : Numbered G d)

/-- The guest's incidence IDs are chosen once. Local requests inherit them
from the global numbering instead of independently choosing IDs. -/
def Numbered.onEmbedding : Numbered F (d ∘ e) where
  tag x y := N.tag (e x) (e.mapNeighborSet x y)
  finiteTag x y hx := N.finiteTag (e x) (e.mapNeighborSet x y) hx
  infiniteTag x y hx := N.infiniteTag (e x) (e.mapNeighborSet x y) hx
  tagInj x hx := (N.tagInj (e x) hx).comp (e.mapNeighborSet x).injective

end NumberTransport

section Capacity
variable {X K R : Type u} (G : SimpleGraph X) (d : X → Cardinal.{u}) (N : Numbered G d) (c : X → R)

def colorCap (b : R → Cardinal.{u}) (t k : Cardinal.{u}) : Role R → Cardinal.{u}
  | .original r => b r
  | .pin _ => t
  | .coding => k

theorem printed_caps {b : R → Cardinal.{u}} {t k : Cardinal.{u}}
    (ht : ℵ₀ ≤ t) (hX : Cardinal.mk X ≤ t) (hK : Cardinal.mk K ≤ t) (hK' : Cardinal.mk K ≤ k)
    (hR : ∀ r, Cardinal.mk {x : X // c x = r} ≤ b r) (z : Role R) :
    Cardinal.mk {x : Encoded (K := K) G d // colors G d N c x = z} ≤ colorCap b t k z := by
  cases z with
  | original z =>
    let f : {x : Encoded (K := K) G d // colors G d N c x = Role.original z} ↪ {x : X // c x = z} := by
      refine ⟨?_,?_⟩
      · rintro ⟨(x|(a|k)),h⟩
        · exact ⟨x,Role.original.inj h⟩
        · exact False.elim (by cases h)
        · exact False.elim (by cases h)
      · rintro ⟨(x|(a|k)),hx⟩ ⟨(y|(b|l)),hy⟩ he
        all_goals try cases hx
        all_goals try cases hy
        exact Subtype.ext (congrArg Sum.inl (congrArg Subtype.val he))
    exact (Cardinal.mk_le_of_injective f.injective).trans (hR z)
  | pin z =>
    exact (Cardinal.mk_subtype_le _).trans (encoded_card G d ht hX hK)
  | coding =>
    let f : {x : Encoded (K := K) G d // colors G d N c x = Role.coding} ↪ K := by
      refine ⟨?_,?_⟩
      · rintro ⟨(x|(a|k)),h⟩
        · exact False.elim (by cases h)
        · exact False.elim (by cases h)
        · exact k
      · rintro ⟨(x|(a|k)),hx⟩ ⟨(y|(b|l)),hy⟩ he
        all_goals try cases hx
        all_goals try cases hy
        exact Subtype.ext (congrArg (fun k => Sum.inr (Sum.inr k)) he)
    exact (Cardinal.mk_le_of_injective f.injective).trans hK'

end Capacity

#print axioms Numbered.onEmbedding
#print axioms printed_caps
#print axioms realization
#print axioms raw_bound

end Encoder

end
end IU.Root.TwoPosition.FiniteIncidence

