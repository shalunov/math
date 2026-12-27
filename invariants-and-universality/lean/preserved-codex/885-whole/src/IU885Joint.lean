import IU885Precision

/-! The simultaneous conditional splitter for the actual representing graph.
A single remote clopen bit works for every positive event of the given bank. -/
namespace InvariantsUniversality.Internal884.Q885.Split
open ZF InvariantsUniversality.Internal884.Bind Transfer
open IU822Internal.Budget
universe u
variable {M : Type u} [lang.Structure M] [ZF M]
set_option maxRecDepth 10000
set_option maxHeartbeats 6000000

variable {Q p W ρ A B C J T S I R x y z m n U V : M}
variable {H K d s : Amount M}

def Complement (J U V : M) := ∀ j, j ∈ₘ V ↔ j ∈ₘ J ∧ ¬j ∈ₘ U

theorem colored_rows (q : Sub T (prod J x)) (b : Complement J U V)
    (e : Pieces U T B C) : Rows T U B ∧ Rows T V C := by
  refine ⟨fun i => ?_,fun i => ?_⟩
  · rw [e.1]
    exact Iff.rfl
  rw [e.2]
  apply and_congr_right
  intro hi
  obtain ⟨j,k,l,_,rfl⟩ := prod_elim (q i hi)
  change ¬Colored U (op j k) ↔ Colored V (op j k)
  rw [color_op,color_op,b,and_iff_right l]

theorem Mass.sub (h : RepresentativeLaw Q p W ρ) (i : edge ρ A x)
    (v : Mass ρ m n A U y) : Sub y x := by
  obtain ⟨B,C,_,r,t⟩ := v
  exact h.law.mono (IU851.Join.host (model M)) (IU851.Join.sameOmega (model M))
    t i (fun _ a => ((r _).mp a).1)

theorem two_bits (h : RepresentativeLaw Q p W ρ) (k : n ∈ₘ ωₘ) (a : Alphabet m n J)
    (f : FloorAt ρ I K.val) (pk : 0 < K) (pd : 0 < d)
    (r : d = 2*H*K*s) (j : card J ≤ s) (t : Sub U J) (c : Complement J U V)
    (u : A ∈ₘ I) (i : edge ρ A x) (g : Samples ρ m n J d.val A T)
    (b : ¬ Bad s.val T U) (w : Mass ρ m n A U y) (v : Mass ρ m n A V z) :
    Capped H.val x y ∧ Capped H.val x z := by
  by_cases empty : IU845.EmptySet x
  · exact ⟨fun _ _ e => (empty _ (w.sub h i _ (edge_iff.mp e))).elim,
      fun _ _ e => (empty _ (v.sub h i _ (edge_iff.mp e))).elim⟩
  have l := f.2.2 _ u _ i empty
  have kj := Column.k_subset (k_nat n k).power a.sub
  have kt := Column.k_subset (kj.product (k_nat _ (nat822.mp d.ok))) g.sub
  obtain ⟨B,C,e⟩ := pieces U T
  obtain ⟨o,o'⟩ := colored_rows g.sub c e
  have m' := totals h a k i pd g (sub_self J) (Rows.all g.sub) (Mass.full h a i)
  have by' := (totals h a k i pd g t o w).1
  have bz := (totals h a k i pd g (fun _ h => ((c _).mp h).1) o' v).1
  have l' := (e.count kt).2.2
  have nc := mt (bad_iff kt e).mpr b
  have hx := (h.law.1.pair i).2
  refine ⟨conditional hx (w.unit h) pd pk l r j ?_ m' by',
    conditional hx (v.unit h) pd pk l r j ?_ m' bz⟩
  · rw [two_mul,l',add_assoc]
    exact add_le_add le_rfl (le_of_not_gt (fun p => nc (.inr p)))
  · rw [two_mul,l',add_comm (card B),add_assoc]
    exact add_le_add le_rfl (le_of_not_gt (fun p => nc (.inl p)))

def Works (ρ I m n H U : M) := ∃ J V, Alphabet m n J ∧ Sub U J ∧ Complement J U V ∧
  ∀ A, A ∈ₘ I → ∀ x y z, edge ρ A x → Mass ρ m n A U y → Mass ρ m n A V z →
    Capped H x y ∧ Capped H x z

theorem split_bank (h : RepresentativeLaw Q p W ρ) (q : QuotientProjection Q p)
    (w : Nonprincipal Q W) (k : m ∈ₘ ωₘ) (l : Bank ρ I) (j : 0 < H) :
    ∃ n U, n ∈ₘ ωₘ ∧ m ∈ₘ n ∧ Works ρ I m n H.val U := by
  obtain ⟨K,pk,f⟩ := floor_bound h l
  obtain ⟨E,e,t⟩ := fine (card I) j pk
  have pe := lt_trans zero_lt_one e
  let v : Price M := ⟨1,E,pe⟩
  have ve : 0 < v := (IU822Internal.Fair.Q.pos_iff _).mpr zero_lt_one
  have ev : v < 1 := (lt_one _).mpr e
  obtain ⟨n,kn,r,b⟩ := h.uniform_suffix q w k (price_positive ve ev)
  obtain ⟨J,a⟩ := alphabet m n
  obtain ⟨d,s,pd,ps,o,g,z,y⟩ := t (card J)
  obtain ⟨R,_,hR⟩ := table_graph ρ m n J d.val I
  have tab := grid h l kn a pe b pd o y hR
  have kj := Column.k_subset (k_nat n kn).power a.sub
  obtain ⟨U,u,l'⟩ := simultaneous l.1 kj (k_nat _ (nat822.mp d.ok)) ps tab
  obtain ⟨V,c⟩ := separation J (fun j => ¬ j ∈ₘ U) (by iu884_formula)
  refine ⟨n,U,kn,r,J,V,a,power_spec.mp u,c,?_⟩
  intro A i x y' z' x' ey ez
  obtain ⟨T,t'⟩ := samples ρ m n J d.val A
  exact two_bits h kn a f pk pd g z (power_spec.mp u) c i x' t'
    (l' A i T ((hR _ _).mpr ⟨i,t'⟩)) ey ez

theorem complementary (a : Alphabet m n J) (b : Sub U J) (c : Complement J U V)
    (t : Span m n U B) (r : Span m n V C) : IU845.Diff (power ωₘ) B C := by
  intro x
  change x ∈ₘ C ↔ x ∈ₘ power ωₘ ∧ ¬x ∈ₘ B
  rw [r,t]
  constructor
  · rintro ⟨e,j,k,y'⟩
    refine ⟨power_spec.mpr e,?_⟩
    rintro ⟨_,i,u,z'⟩
    obtain ⟨p',ne⟩ := (c _).mp k
    have l := a.unique (b _ u) p' (fun i v q => (z' i v q).trans (y' i v q).symm)
    exact ne (l ▸ u)
  · rintro ⟨v,z'⟩
    obtain ⟨e,j,k,y'⟩ := (a.full x).mp v
    exact ⟨e,j,(c j).mpr ⟨k,fun g => z' ⟨e,j,g,y'⟩⟩,y'⟩

