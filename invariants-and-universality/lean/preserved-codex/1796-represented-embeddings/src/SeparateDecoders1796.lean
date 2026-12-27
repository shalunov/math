import ReadDecoder1796

noncomputable section
namespace IU1796.WordHost
open Cardinal Filter Topology EastonBV EastonBV.Name IU1631 IU1632 IU1794.Extension UniformSpace
open FixedCardinal FixedCardinal.SectionHost IU1796.Selector
universe u
variable {M : Hull.{u}} {G : Generic M C.{u}}

variable {J : Type u} {X : Axis.{u}}

theorem disagreement {Y : Type u} (a b : Y → ℕ → C.{u})
    (miss : ∀ c, (∀ x k, c ⊓ a x k = c ⊓ b x k) → c = ⊥) :
    ∀ᶠ M in club, ∀ G : Generic M C.{u}, ¬∀ x, Has M x → ∀ k,
      G.holds (a x k) ↔ G.holds (b x k) := by
  have r := Truth.allS fun x => allCount fun k =>
    ((Truth.atom (a x k)).imp (Truth.atom (b x k))).and
      ((Truth.atom (b x k)).imp (Truth.atom (a x k)))
  have z := r.no (miss _ (fun x k => by
    have e := (iInf_le (fun y => ⨅ i, (a y i ⇨ b y i) ⊓ (b y i ⇨ a y i)) x).trans (iInf_le
      (fun i => (a x i ⇨ b x i) ⊓ (b x i ⇨ a x i)) k)
    exact le_antisymm (le_inf inf_le_left (le_himp_iff.mp (e.trans inf_le_left)))
      (le_inf inf_le_left (le_himp_iff.mp (e.trans inf_le_right)))))
  filter_upwards [z] with M h G p
  exact h G fun x hx k => ⟨(p x hx k).mp,(p x hx k).mpr⟩

def Separates (b : J → Selector.Row.{u}) (A : BitTable X) : Prop :=
  ∀ j (q : ℚ) (m : ℕ) (L : ∀ i, IU179.Face (X m) i → ℕ → Choice.{u}),
    ∀ᶠ M in club, ∀ G : Generic M C.{u}, ¬∀ x, Has M x → ∀ k,
      G.holds (A m x k) ↔
        G.holds (decodeSum (b j) q (fun i => L i (IU179.erase x i) k))

theorem separate (gch : GCH.{u}) (sz : #J < 2 ^ K) (b : J → Selector.Row.{u}) :
    ∃ (X : Axis.{u}) (A : BitTable X), (∀ m i, #(X m i) ≤ fixedTheta) ∧
      (∀ m, Nonempty (∀ i, X m i)) ∧ Separates b A := by
  have hi : #Choice.{u} = K := (index_card _).trans (fixed_cohen gch).partitions
  have eq : #(ℕ → Choice.{u}) = #Label.{u} := by
    rw [mk_arrow,lift_uzero,hi,mk_nat,lift_aleph0,Label,Color,mk_ord_toType,K,fixedK_power gch]
  obtain ⟨e⟩ := Cardinal.eq.mp eq
  let D (m : ℕ) (j : J × ULift.{u} ℚ) (c : Fin (m+2) → Label.{u}) (k : ℕ) :=
    decodeSum (b j.1) j.2.down (fun i => e.symm (c i) k)
  have size : #(J × ULift.{u} ℚ) < 2 ^ K := by
    rw [mk_prod,lift_id,lift_id,mk_uLift,Cardinal.mkRat,lift_aleph0]
    exact mul_lt_of_lt (fixedK_uncountable.le.trans (cantor _).le) sz
      (fixedK_uncountable.trans (cantor _))
  choose X hx ne A miss using fun m : ℕ => missed gch size (m+2) (by omega) (D m)
  refine ⟨X,A,hx,ne,fun j q m L => disagreement _ _ ?_⟩
  intro c hc
  refine miss m (j,⟨q⟩) (fun t y => e (L t y)) c ?_
  intro x k
  simpa only [D,Equiv.symm_apply_apply] using hc x k

end IU1796.WordHost
