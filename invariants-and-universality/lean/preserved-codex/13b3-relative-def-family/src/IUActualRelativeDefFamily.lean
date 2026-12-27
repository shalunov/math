import IUActualRelativePredicateTruth

/-!
# Collecting the definable subsets for a separate predicate

A common earlier level contains D and P. Its successor contains every
subset of D definable using P, since the defining formula can be guarded
and interpreted with D and P as two parameters. Only the ambient level
uses the Separation schema. The resulting family has a uniform formula.
-/

noncomputable section
namespace IU.CardinalFoundation.Relative
open FirstOrder FirstOrder.Language Internal
universe u
attribute [local instance] Internal.structureOnX

/-- Move the definition to any transitive Y containing D and P. The free
argument is guarded separately from the relativized bound variables.
The ambient unary predicate B need have no connection with P. -/
theorem DefinableOver.guard_in_transitive {Y : ZFSet.{u}} (tr : Y.IsTransitive)
    (B : ZFSet.{u}) (D P : Y) {z : ZFSet.{u}} (hz : DefinableOver P.val D.val z) :
    DefinableOver B Y z := by
  let := structureOn B Y
  obtain ⟨sub,n,φ,p,t⟩ := hz
  let lift : ↥D.val → ↥Y := fun x => ⟨_,tr.mem_trans x.property D.property⟩
  let σ : Fin (n+1) → Fin (n+3) := Fin.cons 0 (fun i => i.succ.succ.succ)
  let q : Fin (n+2) → ↥Y := Fin.cons D (Fin.cons P (lift ∘ p))
  let test : language.Formula (Fin (n+3)) := predicateAt 2 (within σ 1 φ)
  let guard : language.Formula (Fin (n+3)) :=
    Relations.formula₂ (L := language) Rel.mem (.var 0) (.var 1)
  refine ⟨fun _ hx => tr.mem_trans (sub hx) D.property,n+2,guard ⊓ test,q,?_⟩
  intro x
  have hg : guard.Realize (Fin.cons x q) ↔ x.val ∈ D.val := by
    unfold guard
    rw [Formula.realize_rel₂]
    rfl
  rw [Formula.realize_inf,hg]
  have onD (hx : x.val ∈ D.val) : test.Realize (Fin.cons x q) ↔ x.val ∈ z := by
    let y : D.val := ⟨x.val,hx⟩
    refine (realize_predicateAt B Y 2 (Fin.cons x q) (within σ 1 φ) default).trans
      (Iff.trans ?_ (t y).symm)
    apply realize_within P.val Y tr D σ 1 (Fin.cons x q) (Fin.cons y p) rfl _
      φ default default (fun i => Fin.elim0 i)
    intro i
    cases i using Fin.cases <;> rfl
  exact ⟨fun hx => ⟨sub hx,(onD (sub hx)).mpr hx⟩,fun ⟨hx,h⟩ => (onD hx).mp h⟩

namespace Internal.World
variable (W : World.{u})

/-- The ordinal a depends only on D and P. All choices of formula,
parameter arity and parameter tuple share this same successor bound. -/
theorem relativeDefFamilyBound (D P : W.X) :
    ∃ a < W.κ.ord, a + 1 < W.κ.ord ∧
      D.val ∈ W.level W.A a ∧ P.val ∈ W.level W.A a ∧
      W.level W.A (a + 1) ∈ W.X ∧
      ∀ z : ZFSet.{u}, DefinableOver P.val D.val z → z ∈ W.level W.A (a + 1) := by
  have lim := Cardinal.isSuccLimit_ord W.inc.aleph0_lt.le
  obtain ⟨b,hb,hd⟩ := (W.H.limit_iff W.A lim _).mp D.property
  obtain ⟨c,hc,hp⟩ := (W.H.limit_iff W.A lim _).mp P.property
  let a := max b c
  have ha : a < W.κ.ord := max_lt hb hc
  have hs := lim.add_one_lt ha
  have d : D.val ∈ W.level W.A a := W.H.monotone W.A (le_max_left b c) hd
  have p : P.val ∈ W.level W.A a := W.H.monotone W.A (le_max_right b c) hp
  refine ⟨a,ha,hs,d,p,W.H.mem_of_lt W.A hs,?_⟩
  intro z hz
  exact (W.H.succ W.A a z).mpr
    (DefinableOver.guard_in_transitive (W.H.transitive W.A a) W.A ⟨_,d⟩ ⟨_,p⟩ hz)

/-- Separation on the actual successor level gives the entire family.
The membership equivalence ranges over all ambient sets. -/
theorem relativeDefFamily (D P : W.X) :
    ∃! s : W.X, ∀ z : ZFSet.{u}, z ∈ s.val ↔ DefinableOver P.val D.val z := by
  obtain ⟨a,_,_,_,_,hb,bound⟩ := W.relativeDefFamilyBound D P
  obtain ⟨s,hs⟩ := W.H.separation W.inc W.good W.bound W.small
    ⟨_,hb⟩ (m := 2) ![D,P] relativeDefMember.{u}
  have test (z : W.X) : z.val ∈ s.val ↔
      z.val ∈ W.level W.A (a+1) ∧ DefinableOver P.val D.val z.val :=
    (hs z).trans (and_congr_right fun _ => W.realize_relativeDefMember z D P)
  have spec (z : ZFSet.{u}) : z ∈ s.val ↔ DefinableOver P.val D.val z := by
    constructor
    · intro h
      exact ((test ⟨_,W.tr.mem_trans h s.property⟩).mp h).2
    · intro h
      have hz := bound z h
      exact (test ⟨_,W.tr.mem_trans hz hb⟩).mpr ⟨hz,h⟩
  exact ⟨s,spec,fun t ht => Subtype.ext (ZFSet.ext fun z => (ht z).trans (spec z).symm)⟩

end Internal.World

/-- Given a test in the first coordinate, replace that coordinate by
its extension. The remaining free variables keep their positions. -/
def extensionFormula {n : ℕ} (test : language.Formula (Fin (n+1))) :
    language.Formula (Fin (n+1)) :=
  let arg : Fin (n+1) → Fin (n+1) ⊕ Fin 1 :=
    Fin.cons (.inr 0) (fun i => .inl i.succ)
  ((Relations.formula₂ (L := language) Rel.mem (.var (.inr 0)) (.var (.inl 0))).iff
    (test.relabel arg)).iAlls (Fin 1)

theorem realize_extensionFormula {n : ℕ} (W : World.{u}) (test : language.Formula (Fin (n+1)))
    (s : W.X) (p : Fin n → ↥W.X) :
    (extensionFormula test).Realize (Fin.cons s p) ↔
      ∀ z : W.X, z.val ∈ s.val ↔ test.Realize (Fin.cons z p) := by
  let arg : Fin (n+1) → Fin (n+1) ⊕ Fin 1 :=
    Fin.cons (.inr 0) (fun i => .inl i.succ)
  have e (v : Fin 1 → ↥W.X) :
      Sum.elim (Fin.cons s p) v ∘ arg = Fin.cons (v 0) p := by
    funext i
    cases i using Fin.cases <;> simp [arg]
  rw [extensionFormula,Formula.realize_iAlls]
  simp only [Formula.realize_iff,Formula.realize_rel₂,Formula.realize_relabel]
  constructor
  · intro h z
    have hz := h (fun _ => z)
    rw [e] at hz
    exact hz
  · intro h v
    rw [e]
    exact h (v 0)

/-- Free coordinates are the proposed family, its domain and the predicate. -/
def relativeDefFamilyFormula : language.Formula (Fin 3) :=
  extensionFormula (n := 2) relativeDefMember.{u}

/-- The decoded variant takes only the family and domain. -/
def decodedDefFamilyFormula : language.Formula (Fin 2) :=
  extensionFormula (n := 1) decodedDefMember.{u}

namespace Internal.World
variable (W : World.{u})

/-- For an internal family s, both sides of the elementwise test have
support in X. On the right this follows from the one common early bound. -/
theorem relativeDefFamily_all (s D P : W.X) :
    (∀ z : W.X, z.val ∈ s.val ↔ DefinableOver P.val D.val z.val) ↔
      ∀ z : ZFSet.{u}, z ∈ s.val ↔ DefinableOver P.val D.val z := by
  refine ⟨?_,fun h z => h z.val⟩
  obtain ⟨_,_,_,_,_,hb,bound⟩ := W.relativeDefFamilyBound D P
  intro h z
  exact ⟨fun hz => (h ⟨_,W.tr.mem_trans hz s.property⟩).mp hz,
    fun hz => (h ⟨_,W.tr.mem_trans (bound z hz) hb⟩).mpr hz⟩

theorem realize_relativeDefFamilyFormula (s D P : W.X) :
    relativeDefFamilyFormula.{u}.Realize ![s,D,P] ↔
      ∀ z : ZFSet.{u}, z ∈ s.val ↔ DefinableOver P.val D.val z := by
  refine (realize_extensionFormula (n := 2) W relativeDefMember.{u} s ![D,P]).trans ?_
  refine Iff.trans ?_ (W.relativeDefFamily_all s D P)
  exact forall_congr' fun z => iff_congr Iff.rfl (W.realize_relativeDefMember z D P)

theorem unique_relativeDefFamilyFormula (D P : W.X) :
    ∃! s : W.X, relativeDefFamilyFormula.{u}.Realize ![s,D,P] := by
  obtain ⟨s,hs,uniq⟩ := W.relativeDefFamily D P
  exact ⟨s,(W.realize_relativeDefFamilyFormula s D P).mpr hs,
    fun t ht => uniq t ((W.realize_relativeDefFamilyFormula t D P).mp ht)⟩

/-- In the packed application, decode the independent predicate once.
For each D the unique family has an internal definition with only s and D
free. The ambient predicate throughout the construction is still W.A. -/
theorem decodedDefFamily {a γ : Ordinal.{u}} {A : ZFSet.{u}}
    (E : a.ToType → a.ToType → Prop) (r : a.ToType)
    (hA : A ⊆ γ.toZFSet) (hB : W.A = TwoTracks.pack E r γ A) :
    ∃ P : W.X, P.val = A ∧
      (∀ v : Fin 5 → ↥W.X, twoTracksFormula.{u}.Realize v → v 4 = P) ∧
      ∀ D : W.X,
        (∀ s : W.X, decodedDefFamilyFormula.{u}.Realize ![s,D] ↔
          ∀ z : ZFSet.{u}, z ∈ s.val ↔ DefinableOver A D.val z) ∧
        (∃! s : W.X, ∀ z : ZFSet.{u}, z ∈ s.val ↔ DefinableOver A D.val z) ∧
        ∃! s : W.X, decodedDefFamilyFormula.{u}.Realize ![s,D] := by
  obtain ⟨P,hp,unique,truth⟩ := W.decodedPredicateTruth E r hA hB
  refine ⟨P,hp,unique,?_⟩
  intro D
  have test := (truth D).2.2.1
  rw [← hp] at test ⊢
  have read (s : W.X) : decodedDefFamilyFormula.{u}.Realize ![s,D] ↔
      ∀ z : ZFSet.{u}, z ∈ s.val ↔ DefinableOver P.val D.val z := by
    refine (realize_extensionFormula (n := 1) W decodedDefMember.{u} s ![D]).trans ?_
    refine Iff.trans ?_ (W.relativeDefFamily_all s D P)
    exact forall_congr' fun z => iff_congr Iff.rfl (test z)
  refine ⟨read,W.relativeDefFamily D P,?_⟩
  obtain ⟨s,hs,uniq⟩ := W.relativeDefFamily D P
  exact ⟨s,(read s).mpr hs,fun t ht => uniq t ((read t).mp ht)⟩

end Internal.World
end IU.CardinalFoundation.Relative
