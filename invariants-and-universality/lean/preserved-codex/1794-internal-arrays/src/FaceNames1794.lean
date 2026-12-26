import IUInternalMissingFaces1794

/-! Boolean values over all names for the actual family and ordinal
graphs of §17.9.4. The fragment is used only for reflection. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1794.Extension.Internal.Full
open Filter Cardinal EastonBV EastonBV.Name IU1631 IU1632
universe u
variable {B I : Type u} [CompleteBooleanAlgebra B] {M : Hull.{u}}
  {κ θ : Cardinal.{u}} {G : Generic M B}

theorem reflect {a b : B} (h : ∀ᶠ M in club, ∀ G : Generic M B, G.holds a → G.holds b) :
    a ≤ b := by
  by_contra hn
  have p : ⊥ < a ⊓ bᶜ := bot_lt_iff_ne_bot.mpr fun e =>
    hn (le_compl_iff_disjoint_right.mpr (disjoint_iff_inf_le.mpr e.le) |>.trans_eq (compl_compl b))
  obtain ⟨M,hm,_,hh,hr,hp⟩ := cofinal
    (h.and ((rich (B := B)).and (has (a ⊓ bᶜ)))) Set.countable_empty
  obtain ⟨G,hG⟩ := exist_through hm hr hp p
  exact G.noCompl (G.inf.mp hG).2 (hh G (G.inf.mp hG).1)

def someN (G : Generic M B) (A : Name B) (P : Name B → Prop) :=
  ∃ x, Own M x ∧ In G x A ∧ P x
def allN (G : Generic M B) (A : Name B) (P : Name B → Prop) :=
  ∀ x, Own M x → In G x A → P x

theorem exT (A : Name B) {f : Name B → B} {R : Name B → Predicate B}
    (h : ∀ i, Truth (f i) (R i)) :
    Truth (allNameSome A f) (fun M G => someN G A (fun i => R i M G)) := by
  exact Truth.some fun i => (Truth.atom (mem i A)).and (h i)

theorem allT (A : Name B) {f : Name B → B} {R : Name B → Predicate B}
    (h : ∀ i, Truth (f i) (R i)) :
    Truth (allNameAll A f) (fun M G => allN G A (fun i => R i M G)) := by
  exact Truth.all fun i => (Truth.atom (mem i A)).imp (h i)

variable (m : Interpretation G κ θ) {a b f : Name B} {x y z : SetObj.{u}}
def Ref (a : Name B) (x : SetObj.{u}) :=
  ∃ h : Own M a, x.Equiv (collapse m.model.founded (value G a h))

theorem ref (h : Own M a) : Ref m a (collapse m.model.founded (value G a h)) :=
  ⟨h,PSet.Equiv.refl _⟩

theorem edge (ha : Ref m a x) (hb : Ref m b y) (hf : Ref m f z) :
    In G (pair a b) f ↔ pairSet x y ∈ z := by
  obtain ⟨_,ea⟩ := ha
  obtain ⟨_,eb⟩ := hb
  obtain ⟨_,ef⟩ := hf
  exact (pair_transport _ m.model.ext m.kur ea eb ef).symm

theorem member (ha : Ref m a x) (hb : Ref m b y) : In G a b ↔ x ∈ y := by
  obtain ⟨_,ea⟩ := ha
  obtain ⟨_,eb⟩ := hb
  rw [PSet.Mem.congr_left ea,PSet.Mem.congr_right eb,collapse_belongs _ m.model.ext]
  rfl

theorem represented (hx : x ∈ m.U) : ∃ a : Name B, Ref m a x := by
  obtain ⟨v,hv⟩ := PSet.mem_def.mp hx
  change World G at v
  change x.Equiv (collapse m.model.founded v) at hv
  induction v using Quotient.inductionOn with
  | _ v => exact ⟨_,v.property,hv⟩

theorem inside (ha : Ref m a x) : x ∈ m.U := by
  obtain ⟨_,e⟩ := ha
  exact (PSet.Mem.congr_left e).mpr (inUniverse _ _)

variable {P : Name B → Prop} {Q : SetObj.{u} → Prop}

theorem exR (ha : Ref m a x)
    (h : ∀ i j, Ref m i j → (P i ↔ Q j)) : someN G a P ↔ ∃ j ∈ x, Q j := by
  constructor
  · rintro ⟨i,hi,hm,hp⟩
    exact ⟨_,(member m (ref m hi) ha).mp hm,(h _ _ (ref m hi)).mp hp⟩
  · rintro ⟨j,hj,hq⟩
    obtain ⟨i,e⟩ := represented m (transitive _ (inside m ha) hj)
    exact ⟨i,e.choose,(member m e ha).mpr hj,(h i j e).mpr hq⟩

theorem allR (ha : Ref m a x)
    (h : ∀ i j, Ref m i j → (P i ↔ Q j)) : allN G a P ↔ ∀ j ∈ x, Q j := by
  constructor
  · intro u j hj
    obtain ⟨i,e⟩ := represented m (transitive _ (inside m ha) hj)
    exact (h i j e).mp (u _ e.choose ((member m e ha).mpr hj))
  · intro u i hi hm
    exact (h i _ (ref m hi)).mpr (u _ ((member m (ref m hi) ha).mp hm))

theorem graphs (ha : Ref m a x) (hb : Ref m b y) (h : ∀ i j, Ref m i j → (P i ↔ Q j)) :
    someN G (space a b) P ↔ ∃ j ∈ m.U, SetFunction x y j ∧ Q j := by
  obtain ⟨oa,ea⟩ := ha
  obtain ⟨ob,eb⟩ := hb
  rw [exR m (ref m (m.laws.funs _ oa _ ob).1) h]
  have s := collapse_space m.model.founded m.model.ext m.kur (m.laws.spaceOf oa ob)
  simp only [SetFunction,PSet.Mem.congr_right ea,PSet.Mem.congr_right eb]
  constructor
  · rintro ⟨j,hj,q⟩
    have u := transitive _ (inUniverse m.model.founded _) hj
    exact ⟨_,u,(s _ u).mp hj,q⟩
  · rintro ⟨j,u,hj,q⟩
    exact ⟨_,(s _ u).mpr hj,q⟩

end IU1794.Extension.Internal.Full
end
