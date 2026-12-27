import IUBankStage

/-! Evaluation in a receiving membership model using only the cut filter.
A single set there records the entire indexed sequence of sequences of reals. -/

set_option autoImplicit false
set_option warningAsError true
namespace IU16410.ZFCModel.Bank13B2
open IU16410.ZFCModel
universe u
variable {M : ZFCModel.{u}}


variable {E : ZFCModel.{u}} {a I Q W : M.obj}

/-- A transitive inclusion *between* the two membership interpretations.
Neither membership relation is required to be externally well-founded. -/
structure Inclusion (M E : ZFCModel.{u}) where
  j : M.obj → E.obj
  inj : ∀ x y, j x = j y → x = y
  members : ∀ a t, E.mem t (j a) ↔ ∃ x, M.mem x a ∧ j x = t

namespace Inclusion
variable (e : Inclusion M E)

theorem mem (x y : M.obj) : E.mem (e.j x) (e.j y) ↔ M.mem x y := by
  rw [e.members]
  exact ⟨fun ⟨z,h,p⟩ => (e.inj _ _ p) ▸ h,fun h => ⟨_,h,rfl⟩⟩

theorem pair (x y : M.obj) : e.j (M.pair x y) = E.pair (e.j x) (e.j y) := by
  apply E.laws.ext
  intro t
  rw [e.members,E.laws.pair_spec]
  constructor
  · rintro ⟨z,h,rfl⟩
    exact ((M.laws.pair_spec _ _ _).mp h).imp (congrArg e.j) (congrArg e.j)
  · rintro (h|h)
    · exact ⟨_,(M.laws.pair_spec _ _ _).mpr (.inl rfl),h.symm⟩
    · exact ⟨_,(M.laws.pair_spec _ _ _).mpr (.inr rfl),h.symm⟩

theorem ordered (x y : M.obj) : e.j (M.ordered x y) = E.ordered (e.j x) (e.j y) := by
  unfold Sets.ordered Sets.singleton
  rw [e.pair,e.pair,e.pair]

theorem graph (f x y : M.obj) : E.atPair (e.j f) (e.j x) (e.j y) ↔ M.atPair f x y := by
  unfold Sets.atPair
  rw [← e.ordered,e.mem]

end Inclusion

/-- Pack the nested cut name into a ground relation of pairs ((x,i),p). -/
theorem flatten (hw : atCut M Q I a W) :
    ∃ R, ∀ x, M.mem x a → ∀ i, M.mem i I → ∀ p, M.mem p Q →
      (M.atPair R (M.ordered x i) p ↔ M.mem p (M.app (M.app W x) i)) := by
  obtain ⟨T,hT,g⟩ := hw
  obtain ⟨D,hD⟩ := M.cartesian a I
  obtain ⟨R,hR⟩ := M.relate D Q (M.env W)
    (fun s => ∃ x i f U, s 0 = M.ordered x i ∧ M.atPair (s 2) x f ∧
      M.atPair f i U ∧ M.mem (s 1) U) (by int16410)
  refine ⟨R,?_⟩
  intro x hx i hi p hp
  have m := (hT _).mp (g.2 _ hx).1
  rw [hR.2 _ _ ((hD _).mpr ⟨x,i,hx,hi,rfl⟩) hp]
  constructor
  · rintro ⟨y,k,f,U,b,c,d,t⟩
    obtain ⟨rfl,rfl⟩ := ordered_inj (M := M) b
    change M.atPair W x f at c
    change M.mem p U at t
    rw [← map_at g c] at d
    rw [map_at m d]
    exact t
  · intro v
    exact ⟨x,i,_,_,rfl,(g.2 _ hx).2,(m.2 _ hi).2,v⟩

def cell (E : ZFCModel.{u}) (R H Q x i n : E.obj) :=
  ∃ p, E.mem p Q ∧ E.mem p H ∧ E.atPair R (E.ordered x (E.ordered i n)) p

theorem cell_def (E : ZFCModel.{u}) (r h q x i n : Nat) :
    E.D (fun s => cell E (s r) (s h) (s q) (s x) (s i) (s n)) := by
  have d : E.D (fun s => ∃ p v z, E.mem p (s q) ∧ E.mem p (s h) ∧
      v = E.ordered (s i) (s n) ∧ z = E.ordered (s x) v ∧ E.atPair (s r) z p) := by int16410
  apply d.congr
  intro s
  constructor
  · rintro ⟨p,v,z,b,c,rfl,rfl,t⟩
    exact ⟨p,b,c,t⟩
  · rintro ⟨p,b,c,t⟩
    exact ⟨p,_,_,b,c,rfl,rfl,t⟩

def output (E : ZFCModel.{u}) (a J K Z : E.obj) :=
  ∃ S, (∀ f, E.mem f S ↔ E.Map f J (E.power K)) ∧ E.Map Z a S

theorem decode (E : ZFCModel.{u}) (a J K R H Q : E.obj) :
    ∃ Z, output E a J K Z ∧
      ∀ x, E.mem x a → ∀ i, E.mem i J → ∀ n, E.mem n K →
        (E.mem n (E.app (E.app Z x) i) ↔ cell E R H Q x i n) := by
  obtain ⟨S,hS⟩ := E.map_space J (E.power K)
  obtain ⟨D,hD⟩ := E.relate a S (push K (push R (push H (E.env Q))))
    (fun s => ∀ i t n, E.atPair (s 1) i t → E.mem n (s 2) →
      (E.mem n t ↔ cell E (s 3) (s 4) (s 5) (s 0) i n))
    (by
      apply D.every
      apply D.every
      apply D.every
      apply D.imp
      · apply D.atPair
      apply D.imp
      · apply D.atom
      apply D.iff
      · apply D.atom
      apply cell_def)
  change E.Rel a S D (fun x f => ∀ i t n, E.atPair f i t → E.mem n K →
    (E.mem n t ↔ cell E R H Q x i n)) at hD
  obtain ⟨Z,hZ,v⟩ := select hD (fun x _ => by
    obtain ⟨r,hr⟩ := E.relate J K (push R (push H (push Q (E.env x))))
      (fun s => cell E (s 2) (s 3) (s 4) (s 5) (s 0) (s 1)) (by apply cell_def)
    change E.Rel J K r (cell E R H Q x) at hr
    obtain ⟨f,hf,e⟩ := E.sections J K r
    refine ⟨f,(hS _).mpr hf,?_⟩
    intro i t n p nk
    have ij := (pair_domain hf p).1
    rw [← map_at hf p]
    exact (e _ ij _ nk).trans (hr.2 _ _ ij nk))
  exact ⟨Z,⟨S,hS,hZ⟩,fun x hx i hi n hn =>
    v x hx _ _ _ (((hS _).mp (hZ.2 _ hx).1).2 i hi).2 hn⟩

theorem evaluate_cut (hw : atCut M Q I a W) (hi : M.Product M.omegaOne M.omega I)
    (e : Inclusion M E) (H : E.obj) :
    ∃ Z, output E (e.j a) (e.j M.omegaOne) (e.j M.omega) Z ∧
      ∀ x, M.mem x a → ∀ i, M.mem i M.omegaOne → ∀ n, M.mem n M.omega →
        (E.mem (e.j n) (E.app (E.app Z (e.j x)) (e.j i)) ↔
          readEarly M (fun p => E.mem (e.j p) H ∧ M.mem p Q) W x (M.ordered i n)) := by
  obtain ⟨R,hR⟩ := flatten hw
  obtain ⟨Z,hZ,v⟩ := decode E (e.j a) (e.j M.omegaOne) (e.j M.omega) (e.j R) H (e.j Q)
  refine ⟨Z,hZ,?_⟩
  intro x hx i h n hn
  rw [v _ ((e.mem _ _).mpr hx) _ ((e.mem _ _).mpr h) _ ((e.mem _ _).mpr hn)]
  have t := hR x hx _ ((hi _).mpr ⟨i,n,h,hn,rfl⟩)
  unfold cell
  rw [← e.ordered,← e.ordered]
  constructor
  · rintro ⟨p,pq,g,b⟩
    obtain ⟨u,q,rfl⟩ := (e.members _ _).mp pq
    exact ⟨u,⟨g,q⟩,(t u q).mp ((e.graph _ _ _).mp b)⟩
  · rintro ⟨p,⟨g,q⟩,b⟩
    exact ⟨_,(e.mem _ _).mpr q,g,(e.graph _ _ _).mpr ((t p q).mpr b)⟩

end IU16410.ZFCModel.Bank13B2
