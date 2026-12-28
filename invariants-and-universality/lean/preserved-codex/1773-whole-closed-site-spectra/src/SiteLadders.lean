import SiteTopology

/-! Choosing a tail of a fundamental sequence at each isolated member. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 900000
noncomputable section
universe u
namespace ClosedSites
open Set Cardinal Ordinal Order Filter
open scoped Classical

variable {δ : Ordinal.{u}} {C : Set (Iic δ)}

abbrev Tip (C : Set (Iic δ)) := {x : Iic δ // x ∈ C ∧ ¬ AccPt x (principal C)}

structure Ladder (C : Set (Iic δ)) (p : Iic δ) where
  atN : ℕ → Ordinal.{u}
  increasing : StrictMono atN
  lt : ∀ n, atN n < p.val
  past : ∀ z ∈ C, z < p → ∀ n, z.val < atN n
  tend : ∀ t < p.val, ∃ n, t < atN n

abbrev System (C : Set (Iic δ)) := ∀ p : Tip C, Ladder C p.val

theorem ladder (hc : Admissible C) (p : Tip C) : Nonempty (Ladder C p.val) := by
  have hω := hc.2 _ p.property.1 p.property.2
  have hp := hc.limit p.property.1
  obtain ⟨x,hx,hbound⟩ := gap (mt subspace.mpr p.property.2) hp.pos
  obtain ⟨f,hf⟩ := Ordinal.exists_isFundamentalSeq
    (show p.val.val.cof.ord = ω from hω ▸ Cardinal.ord_aleph0)
  let a : ℕ → Ordinal.{u} := fun n => (f ⟨n,natCast_lt_omega0 n⟩).val
  have inc : StrictMono a := by
    intro m n h
    have lt : (m : Ordinal.{u}) < (n : Ordinal.{u}) := by exact_mod_cast h
    exact hf.strictMono (show (⟨m,natCast_lt_omega0 m⟩ : Iio (ω : Ordinal.{u})) <
      ⟨n,natCast_lt_omega0 n⟩ from lt)
  have reach (t : Ordinal.{u}) (ht : t < p.val.val) : ∃ n, t < a n := by
    have hs := hf.iSup_eq Ordinal.one_lt_omega0
    rw [← hs] at ht
    obtain ⟨⟨j,hj⟩,hj'⟩ := Ordinal.lt_iSup_iff.mp ht
    obtain ⟨n,rfl⟩ := Ordinal.lt_omega0.mp hj
    exact ⟨n,hj'⟩
  obtain ⟨k,hk⟩ := reach x hx
  refine ⟨⟨fun n => a (k+n),fun _ _ e => inc (Nat.add_lt_add_left e _),
    fun n => (f ⟨↑(k+n),natCast_lt_omega0 (k+n)⟩).property,?_,?_⟩⟩
  · exact fun z hz lt n => (hbound z.val ⟨z,hz,rfl⟩ lt).trans_lt
      (hk.trans_le (inc.monotone (Nat.le_add_right _ n)))
  · intro t ht
    obtain ⟨m,hm⟩ := reach t ht
    exact ⟨m,hm.trans_le (inc.monotone (Nat.le_add_left _ _))⟩

def chooseSystem (hc : Admissible C) : System C := fun p => (ladder hc p).some

def unionSites (F : System C) : Set δ.ToType :=
  {j | ∃ p n, position j = (F p).atN n}

theorem in_union (F : System C) (p : Tip C) (n : ℕ) :
    (F p).atN n ∈ position '' unionSites F := by
  obtain ⟨j,hj⟩ := coordinate (((F p).lt n).trans_le p.val.property)
  exact ⟨j,⟨p,n,hj⟩,hj⟩

theorem all_points (hc : Admissible C) (F : System C) :
    C ⊆ accumulation (unionSites F) := by
  intro x
  induction x using WellFoundedLT.induction with
  | ind x earlier =>
    intro hx
    by_cases h : AccPt x (principal C)
    · apply isClosed_iff_accPt.mp (accumulation_closed _) x
      apply subspace.mpr
      obtain ⟨hp,cof⟩ := reaches_iff.mp (subspace.mp h)
      refine reaches_iff.mpr ⟨hp,fun t ht => ?_⟩
      obtain ⟨_,⟨i,hi,rfl⟩,lo,up⟩ := cof t ht
      exact ⟨i.val,⟨i,earlier i up hi,rfl⟩,lo,up⟩
    · let p : Tip C := ⟨x,hx,h⟩
      refine reaches_iff.mpr ⟨(hc.limit hx).pos,fun t ht => ?_⟩
      obtain ⟨n,hn⟩ := (F p).tend t ht
      exact ⟨_,in_union F p n,hn,(F p).lt n⟩

/-- No strictly increasing omega sequence overshooting x can be cofinal
below x. Stop at the first term at least x. -/
private theorem no_early_limit (f : ℕ → Ordinal.{u}) (hf : StrictMono f)
    {x b : Ordinal.{u}} (hb : b < x) (ex : ∃ n, x ≤ f n)
    (hit : ∀ t, b ≤ t → t < x → ∃ n, t < f n ∧ f n < x) : False := by
  obtain ⟨n,_,hn⟩ := hit b le_rfl hb
  have step : ∀ m, f m < x → m < Nat.find ex := by
    intro m hm
    exact lt_of_not_ge fun h => hm.not_ge ((Nat.find_spec ex).trans (hf.monotone h))
  have k : 0 < Nat.find ex := (Nat.zero_le n).trans_lt (step n hn)
  have pr := lt_of_not_ge (Nat.find_min ex (Nat.sub_lt k (by decide : 0 < 1)))
  obtain ⟨m,hm,hm'⟩ := hit (max b (f (Nat.find ex - 1))) (le_max_left _ _) (max_lt hb pr)
  have lo := hf.lt_iff_lt.mp ((le_max_right _ _).trans_lt hm)
  exact (step m hm').not_ge (by omega)

theorem no_extra (hc : Admissible C) (F : System C) :
    accumulation (unionSites F) ⊆ C := by
  intro x hx
  by_contra no
  have away : ¬ AccPt x (principal C) := fun h => no (isClosed_iff_accPt.mp hc.1 _ h)
  obtain ⟨pos,cof⟩ := reaches_iff.mp hx
  obtain ⟨b,hb,g⟩ := gap (mt subspace.mpr away) pos
  have endpoint (p : Tip C) (n : ℕ) (lo : b < (F p).atN n) : x < p.val := by
    rcases lt_trichotomy x p.val with lt|eq|gt
    · exact lt
    · exact (no (eq.symm ▸ p.property.1)).elim
    · exact (lo.not_ge (((F p).lt n).le.trans (g _ ⟨_,p.property.1,rfl⟩ gt))).elim
  obtain ⟨_,⟨j,⟨p,n,e⟩,rfl⟩,lo,hi⟩ := cof b hb
  rw [e] at lo hi
  have xp := endpoint p n lo
  obtain ⟨m,hm⟩ := (F p).tend x.val xp
  refine no_early_limit _ (F p).increasing hb ⟨m,hm.le⟩ ?_
  intro t bt tx
  obtain ⟨_,⟨i,⟨q,k,eq⟩,rfl⟩,u,v⟩ := cof t tx
  rw [eq] at u v
  have xq := endpoint q k (bt.trans_lt u)
  rcases lt_trichotomy p.val q.val with lt|same|gt
  · exact ((show (F q).atN k < p.val.val from v.trans xp).not_ge
      ((F q).past _ p.property.1 lt k).le).elim
  · obtain rfl : p = q := Subtype.ext same
    exact ⟨k,u,v⟩
  · exact ((show (F p).atN n < q.val.val from hi.trans xq).not_ge
      ((F p).past _ q.property.1 gt n).le).elim

theorem reconstruct (hc : Admissible C) (F : System C) : accumulation (unionSites F) = C :=
  Subset.antisymm (no_extra hc F) (all_points hc F)

def stops (hc : Admissible C) := unionSites (chooseSystem hc)

theorem exactly (C : Set (Iic δ)) :
    (∃ S : Set δ.ToType, accumulation S = C) ↔ Admissible C := by
  constructor
  · rintro ⟨S,rfl⟩
    exact forward S
  · exact fun h => ⟨stops h,reconstruct h _⟩

end ClosedSites
end
