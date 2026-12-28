import ProductWidths1634

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000
noncomputable section
namespace IU1634.Internal
open IUActualGroundForcing ZFSet MixedBV.Ground MixedBV.Ground.Relative
universe u
variable {M l : ZFSet.{u}}

/- Below a condition separating the rows of the name, narrow the
left condition until finitely many possible labels remain for each
fixed right-hand width. This uses no external countability of M. -/
variable (B : Ground M l) {P Q R : InternalForcing M} (J : IsProduct P Q R)
    {X Y H σ A i k : ZFSet.{u}}

include B J in
theorem finite_refinement (h : Reading R X Y σ H) (w : IsCohen M A omega Q)
    (p₀ : P.Conditions) (q : Q.Conditions) (z : Separates R H (J.pack p₀ q))
    (p : P.Conditions) (l : P.le p p₀) (i : ZFSet.{u}) (hk : k ∈ omega) :
    ∃ u : P.Conditions, P.le u p ∧
      (Choices P Q X H u.val q.val i k : Set ZFSet.{u}).Finite := by
  by_contra bad
  have more (n : ℕ) : ∃ u : P.Conditions, P.le u p ∧ ∃ S : Set ZFSet.{u},
      S.Finite ∧ S.ncard = n ∧ ∀ x ∈ S, ∃ v : Q.Conditions, Q.le v q ∧
        Positive R H (J.pack u v) x i ∧ Width M v.val k := by
    induction n with
    | zero => exact ⟨p,P.refl _,∅,Set.finite_empty,Set.ncard_empty _,fun _ g => g.elim⟩
    | succ n ih =>
      obtain ⟨u,a,S,b,c,d⟩ := ih
      have inf : (Choices P Q X H u.val q.val i k : Set ZFSet.{u}).Infinite :=
        fun f => bad ⟨u,a,f⟩
      obtain ⟨x,j,y⟩ := inf.exists_notMem_finite b
      obtain ⟨t,v,r,g,o,e⟩ := (choices_iff B J h u q x).mp j
      refine ⟨t,P.trans (p := t) (q := u) (r := p) r a,insert x S,b.insert _,
        (Set.ncard_insert_of_notMem y b).trans (congrArg Nat.succ c),?_⟩
      intro m hm
      rcases Set.mem_insert_iff.mp hm with eq|u'
      · exact ⟨v,g,eq.symm ▸ o,e⟩
      obtain ⟨v',g',o',e'⟩ := d _ u'
      exact ⟨v',g',h.down B (p := J.pack u v') (q := J.pack t v')
        ((J.order _ _ _ _).mpr ⟨r,Q.refl _⟩) o',e'⟩
  obtain ⟨u,a,S,b,c,d⟩ := more (clashBound (k : Set ZFSet.{u}).ncard + 1)
  have x := fixed_left_bound B J h w p₀ q z u (P.trans (p := u) (q := p) (r := p₀) a l)
    hk S b d
  rw [c] at x
  exact (Nat.not_succ_le_self _ x)

def Covered (M O L X H q w p : ZFSet.{u}) :=
  ∃ y ∈ M, ∃ k ∈ M, w = pair y k ∧
    ∃ F ∈ M, Coding M omega F (fun x => x ∈ X ∧ Poss M O L H p q y k x)

def Requirements (P Q : InternalForcing M) (X Y H q : ZFSet.{u}) :=
  relation (prod Y omega) P.carrier (Covered M P.orderCode Q.orderCode X H q)

include B in
theorem requirements_mem (P Q : InternalForcing M) (q : Q.Conditions)
    (hx : X ∈ M) (hy : Y ∈ M) (hh : H ∈ M) : Requirements P Q X Y H q.val ∈ M := by
  have u := P.order_mem
  have v := Q.order_mem
  have t := Q.down Q.carrier_mem q.property
  have n := B.nat
  apply B.rel (B.space.prod hy n) P.carrier_mem
  unfold Covered Coding Poss Reports Width Coding
  internal_def

include B in
theorem requirements_iff (P Q : InternalForcing M) (p : P.Conditions) (q : Q.Conditions)
    (hi : i ∈ Y) (hy : Y ∈ M) (hk : k ∈ omega) :
    pair (pair i k) p.val ∈ Requirements P Q X Y H q.val ↔
      Width M (Choices P Q X H p.val q.val i k) omega := by
  constructor
  · intro m
    obtain ⟨_,_,_,_,_,_,e,F,hF,u,v⟩ := rel_mem.mp m
    obtain ⟨rfl,rfl⟩ := pair_inj.mp e
    exact ⟨_,hF,fun _ h z => u _ h (mem_sep.mp z),v⟩
  rintro ⟨F,hF,u,v⟩
  exact rel_mem.mpr ⟨pair_mem_prod.mpr ⟨hi,hk⟩,p.property,_,B.transitive hy hi,
    _,B.transitive B.nat hk,rfl,_,hF,fun _ h z => u _ h (mem_sep.mpr z),v⟩

end IU1634.Internal
