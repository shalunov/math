import IUBankCardinals

/-! Thin arbitrary internal names for subsets of I. A name is a relation of
labels paired with conditions. No closure of M under external choices is used. -/

set_option autoImplicit false
set_option warningAsError true
namespace IU16410.ZFCModel.Bank13B2
open IU16410.ZFCModel
universe u
variable {M : ZFCModel.{u}}


variable {P L I a i U f : M.obj}

def common (M : ZFCModel.{u}) (P L x y : M.obj) :=
  ∃ r, M.mem r P ∧ M.atPair L r x ∧ M.atPair L r y

def positive (M : ZFCModel.{u}) (P L a i x : M.obj) :=
  M.mem x P ∧ ∃ p, M.mem p P ∧ M.atPair a i p ∧ M.atPair L x p

def anti (M : ZFCModel.{u}) (P L U : M.obj) :=
  ∀ x y, M.mem x U → M.mem y U → common M P L x y → x = y

def thin (M : ZFCModel.{u}) (P L a i U : M.obj) :=
  (∀ x, M.mem x U → positive M P L a i x) ∧ anti M P L U ∧
    ∀ y, positive M P L a i y → ∃ x, M.mem x U ∧ common M P L x y

def chain (M : ZFCModel.{u}) (P L : M.obj) :=
  ∀ U, M.sub U P → anti M P L U → M.AtMost U M.omegaOne

structure OrderOn (M : ZFCModel.{u}) (P L : M.obj) : Prop where
  refl : ∀ p, M.mem p P → M.atPair L p p
  transitive : ∀ p q r, M.mem p P → M.mem q P → M.mem r P →
    M.atPair L p q → M.atPair L q r → M.atPair L p r

theorem thin_def (M : ZFCModel.{u}) (p l a i t : Nat) :
    M.D (fun s => thin M (s p) (s l) (s a) (s i) (s t)) := by
  unfold thin anti positive common
  int16410

theorem thin_exists (ho : OrderOn M P L) (a i : M.obj) :
    ∃ U, M.mem U (M.power P) ∧ thin M P L a i U := by
  obtain ⟨A,hA⟩ := M.cut P (push P (push a (push i (M.env L))))
    (fun s => ∃ p, M.mem p (s 1) ∧ M.atPair (s 2) (s 3) p ∧ M.atPair (s 4) (s 0) p)
    (by int16410)
  change ∀ x, M.mem x A ↔ positive M P L a i x at hA
  obtain ⟨c,hc⟩ := M.relate A A (push P (M.env L))
    (fun s => ∃ r, M.mem r (s 2) ∧ M.atPair (s 3) r (s 0) ∧ M.atPair (s 3) r (s 1))
    (by int16410)
  change M.Rel A A c (common M P L) at hc
  obtain ⟨V,hv,ind,hit⟩ := independent A c (fun x h => by
    have hx := ((hA _).mp h).1
    exact (hc.2 _ _ h h).mpr ⟨x,hx,ho.refl x hx,ho.refl x hx⟩) (fun x y hx hy e => by
      obtain ⟨r,hr,b,d⟩ := (hc.2 _ _ hx hy).mp e
      exact (hc.2 _ _ hy hx).mpr ⟨r,hr,d,b⟩)
  have good (x) (hx : M.mem x V) := (hA _).mp (hv x hx)
  refine ⟨V,(M.laws.power_spec _ _).mpr (fun x h => (good x h).1),good,?_,?_⟩
  · exact fun x y hx hy b => ind _ _ hx hy ((hc.2 _ _ (hv _ hx) (hv _ hy)).mpr b)
  · intro y hy
    obtain ⟨x,hx,b⟩ := hit _ ((hA _).mpr hy)
    exact ⟨x,hx,(hc.2 _ _ (hv _ hx) ((hA _).mpr hy)).mp b⟩

theorem thin_family (ho : OrderOn M P L) (I a : M.obj) :
    ∃ f, M.Map f I (M.power P) ∧ ∀ i, M.mem i I → thin M P L a i (M.app f i) := by
  obtain ⟨r,hr⟩ := M.relate I (M.power P) (push P (push L (M.env a)))
    (fun s => thin M (s 2) (s 3) (s 4) (s 0) (s 1)) (by apply thin_def)
  exact select hr (fun i _ => thin_exists ho a i)

/-- Every row is a set in M and the union of all selected conditions is small in M. -/
theorem thin_total (hc : chain M P L) (hi : M.AtMost I M.omegaOne)
    (hf : M.Map f I (M.power P))
    (h : ∀ i, M.mem i I → thin M P L a i (M.app f i)) :
    ∃ E, M.sub E P ∧ M.AtMost E M.omegaOne ∧
      ∀ i, M.mem i I → M.sub (M.app f i) E := by
  obtain ⟨r,hr⟩ := M.relate I P (M.env f)
    (fun s => ∃ v, M.atPair (s 2) (s 0) v ∧ M.mem (s 1) v) (by int16410)
  change M.Rel I P r (fun i p => ∃ v, M.atPair f i v ∧ M.mem p v) at hr
  obtain ⟨E,hE⟩ := M.cut P (push r (M.env I))
    (fun s => ∃ i, M.mem i (s 2) ∧ M.atPair (s 1) i (s 0)) (by int16410)
  change ∀ p, M.mem p E ↔ M.mem p P ∧ ∃ i, M.mem i I ∧ M.atPair r i p at hE
  have sub : M.sub E P := fun p hp => ((hE p).mp hp).1
  refine ⟨E,sub,cover_bound (r := r) (one_inf M) hi (fun _ q => ((hE _).mp q).2) ?_,?_⟩
  · intro i hit B hB
    have sb : M.sub B (M.app f i) := by
      intro x hx
      obtain ⟨e,b⟩ := (hB _).mp hx
      obtain ⟨v,uv,q⟩ := (hr.2 _ _ hit (sub _ e)).mp b
      rw [map_at hf uv]
      exact q
    exact trans (sub_bound sb) (hc _ ((M.laws.power_spec _ _).mp (hf.2 _ hit).1) (h i hit).2.1)
  · intro i hit p hp
    have q := (h i hit).1 p hp
    exact (hE _).mpr ⟨q.1,i,hit,(hr.2 _ _ hit q.1).mpr ⟨_,(hf.2 _ hit).2,hp⟩⟩

/-- The support is the actual domain of a condition graph in the iteration. -/
def support (M : ZFCModel.{u}) (p x : M.obj) := ∃ v, M.atPair p x v

def countableSupports (M : ZFCModel.{u}) (P : M.obj) :=
  ∀ p, M.mem p P → ∃ s, M.AtMost s M.omega ∧ M.sub s M.omegaTwo ∧
    ∀ x, support M p x ↔ M.mem x s

def early (M : ZFCModel.{u}) (p b : M.obj) :=
  ∀ x, support M p x → M.mem x b

theorem support_bound {E : M.obj} (hs : countableSupports M P)
    (sub : M.sub E P) (sm : M.AtMost E M.omegaOne) :
    ∃ b, M.mem b M.omegaTwo ∧ ∀ p, M.mem p E → early M p b := by
  obtain ⟨r,hr⟩ := M.relate E M.omegaTwo (M.env E)
    (fun s => ∃ v, M.atPair (s 0) (s 1) v) (by int16410)
  change M.Rel E M.omegaTwo r (support M) at hr
  obtain ⟨S,hS⟩ := M.cut M.omegaTwo (push r (M.env E))
    (fun s => ∃ p, M.mem p (s 2) ∧ M.atPair (s 1) p (s 0)) (by int16410)
  change ∀ x, M.mem x S ↔ M.mem x M.omegaTwo ∧ ∃ p, M.mem p E ∧ M.atPair r p x at hS
  have low : M.sub S M.omegaTwo := fun _ h => ((hS _).mp h).1
  have small : M.AtMost S M.omegaOne := by
    apply cover_bound (r := r) (one_inf M) sm (fun _ h => ((hS _).mp h).2)
    intro p hp B hB
    obtain ⟨s,hc,_,eq⟩ := hs p (sub p hp)
    refine trans (sub_bound (b := s) ?_) (trans hc (count_bound M))
    intro x hx
    obtain ⟨u,v⟩ := (hB _).mp hx
    exact (eq _).mp ((hr.2 _ _ hp (low _ u)).mp v)
  obtain ⟨b,hb,dom⟩ := strict_bound low small
  refine ⟨b,hb,?_⟩
  intro p hp x hx
  obtain ⟨s,_,l,eq⟩ := hs p (sub p hp)
  have d := l _ ((eq _).mp hx)
  exact dom _ ((hS _).mpr ⟨d,p,hp,(hr.2 _ _ hp d).mpr hx⟩)

end IU16410.ZFCModel.Bank13B2
