import IU841Tape

/-! Compact-quota attainment from internal trace regularity and a largest law. -/
open FirstOrder
namespace IU841.Data
universe u
variable {M : Type u} [Language.graph.Structure M] {d : Data M}
  {K R P L T D Z : M}
def finite (d : Data M) (p : M) := d.law (fun a => sub a d.Y) p
def largest (d : Data M) (K R : M) := d.represented R ∧ below R K ∧
  ∀ p, d.represented p → below p K → below p R
def trace (d : Data M) (p r : M) :=
  ∀ a v, ap p a v →
    ∃ l h, ap r l v ∧ ap r h v ∧
      (∀ x, E x l → ∃ y, ap d.q x y ∧ E y a) ∧
      (∀ x y, ap d.q x y → E y a → E x h)
def imageQ (d : Data M) (a : M) (y : M) := ∃ x, E x a ∧ ap d.q x y
def quota (d : Data M) (K m : M) :=
  (∃ r, d.cap K r ∧ ap r d.C m) ∧
  (∀ r, d.cap K r → ∃ v, ap r d.C v ∧ le v m)

theorem Inputs.imageSet (h : d.Inputs K) (a : M) :
    ∃ b, sub b d.Y ∧ spec b (d.imageQ a) := by
  have hd : (Set.univ : Set M).Definable₁ Language.graph {y | d.imageQ a y} := by
    change Form.P (fun v : Fin 1 → M => ∃ x, E x a ∧ ap d.q x (v 0))
    apply Form.ex
    exact Form.both (Form.mem (Form.varAt _) (Form.param _))
      (Form.apDef (Form.param _) (Form.varAt _) (Form.varAt _))
  obtain ⟨b,hb⟩ := h.zf.separation _ hd d.Y
  refine ⟨b,fun _ hi => ((hb _).mp hi).1, fun y => (hb y).trans ⟨And.right,?_⟩⟩
  rintro ⟨x,hx,hq⟩
  exact ⟨(apTyped h.quotientMap.1 hq).2,x,hx,hq⟩

theorem Inputs.traceMass (h : d.Inputs K) {p r m : M}
    (hr : d.law d.bor r) (ht : d.trace p r) (hm : ap p d.Y m) : ap r d.C m := by
  obtain ⟨_,b,_,hb,_,he⟩ := ht d.Y m hm
  have heq : b = d.C := by
    apply h.zf.ext
    intro x
    refine ⟨(apTyped hr.1.1 hb).1.1 x, ?_⟩
    intro hx
    obtain ⟨y,hy,_⟩ := h.quotientMap.2 x hx
    exact he x y hy.2 hy.1
  exact heq ▸ hb

/-- The required raw regularity interface. The inner approximation field
concerns a single Borel set of a single internal Borel law. -/
structure Regularity (d : Data M) : Prop where
  traceExists : ∀ r, d.law d.bor r → ∃ p, d.finite p ∧ d.trace p r
  closedBorel : ∀ a, d.compact a → d.bor a
  rawMono : ∀ r, d.law d.bor r → ∀ a b u v, ap r a u → ap r b v →
    sub a b → le u v
  inner : ∀ r, d.law d.bor r → ∀ a u v, ap r a u → d.num v →
    (∀ c x, d.compact c → sub c a → ap r c x → le x v) → le u v
  mono : ∀ p, d.finite p → ∀ a b u v, ap p a u → ap p b v →
    sub a b → le u v

theorem capacityAttained (h : d.Inputs K) (reg : d.Regularity)
    {m : M} (lr : d.largest K R) (hm : ap R d.Y m) : d.quota K m := by
  obtain ⟨r,hr,ht⟩ := lr.1.2
  constructor
  · refine ⟨r,⟨hr,?_⟩,h.traceMass hr ht hm⟩
    intro a ha
    obtain ⟨b,hb,hib⟩ := h.imageSet a
    obtain ⟨x,hx,_⟩ := hr.1.2 a (reg.closedBorel a ha)
    obtain ⟨v,hv,_⟩ := lr.1.1.1.2 b hb
    obtain ⟨y,hy,_⟩ := h.prior.1.1.2 b hb
    obtain ⟨_,c,_,hc,_,hi⟩ := ht b v hv.2
    refine ⟨x,y,hx.2,⟨b,hib,hy.2⟩,num_le_trans hv.1 hx.1
      (reg.rawMono r hr a c x v hx.2 hc ?_) (lr.2.1 b _ _ hv.2 hy.2)⟩
    intro t ht'
    obtain ⟨u,hu,_⟩ := h.quotientMap.2 t (ha.1 t ht')
    exact hi t u hu.2 ((hib u).mpr ⟨t,ht',hu.2⟩)
  · intro ρ hρ
    obtain ⟨p,hp,htr⟩ := reg.traceExists ρ hρ.1
    have rep : d.represented p := ⟨hp,ρ,hρ.1,htr⟩
    have bound : below p K := by
      intro a u v hu hv
      have vn := (apTyped h.prior.1.1.1 hv).2
      obtain ⟨c,_,hc,_,hsub,_⟩ := htr a u hu
      apply reg.inner ρ hρ.1 c u v hc vn
      intro k x hk hkc hx
      obtain ⟨x',y,hx',⟨b,hb,hy⟩,hle⟩ := hρ.2 k hk
      obtain rfl := apUnique hρ.1.1 hx hx'
      apply num_le_trans (apTyped h.prior.1.1.1 hy).2 (apTyped hρ.1.1.1 hx).2 hle
      apply reg.mono K h.prior.1 b a y v hy hv
      intro t htb
      obtain ⟨i,hi,hq⟩ := (hb _).mp htb
      obtain ⟨j,hq',hj⟩ := hsub i (hkc _ hi)
      obtain rfl := apUnique h.quotientMap hq hq'
      exact hj
    obtain ⟨v,hv,_⟩ := hp.1.2 _ (subRefl _)
    exact ⟨v,h.traceMass hρ.1 htr hv.2,lr.2.2 p rep bound d.Y v m hv.2 hm⟩

end IU841.Data
