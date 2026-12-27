import DouchaAmbientMassTags16410

/-! Enlarge an actual common finite denominator without changing any
coded prefix's value. The witness sets stay inside the same model. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 67000000
set_option maxRecDepth 18000

namespace IU16410.DouchaMixed
open ZFCModel SINMetric DouchaRoster
variable {M : ZFCModel.{0}}

def TaggedAt (M : ZFCModel.{0}) (z one A B T : M.obj) : Prop :=
  ∀ x, M.mem x T ↔ (∃ u, M.mem u A ∧ x = M.ordered z u) ∨
    (∃ u, M.mem u B ∧ x = M.ordered one u)

theorem dTaggedAt (M : ZFCModel.{0}) (z one A B T : Nat) :
    M.D (fun e => TaggedAt M (e z) (e one) (e A) (e B) (e T)) := by
  unfold TaggedAt
  sets16410

def FiniteAt (M : ZFCModel.{0}) (w T : M.obj) : Prop := ∃ j, M.mem j w ∧ M.Equinum T j

theorem dFiniteAt (M : ZFCModel.{0}) (w T : Nat) :
    M.D (fun e => FiniteAt M (e w) (e T)) := by
  unfold FiniteAt
  sets16410

def TapeMassAt (M : ZFCModel.{0}) (w z D T x : M.obj) : Prop :=
  ∃ a b, x = M.ordered a b ∧ M.mem a w ∧ M.mem b w ∧ b ≠ z ∧ TokenMass M T D a b

-- x+y and u+v are the two sides of the displayed cross-balance.
def CommonMassBalanceAt (M : ZFCModel.{0}) (w z one x y u v : M.obj) : Prop :=
  ∃ D A B C E P Q, M.mem D w ∧ D ≠ z ∧
    FiniteAt M w A ∧ FiniteAt M w B ∧ FiniteAt M w C ∧ FiniteAt M w E ∧
    TapeMassAt M w z D A x ∧ TapeMassAt M w z D B y ∧ TapeMassAt M w z D C u ∧ TapeMassAt M w z D E v ∧
    TaggedAt M z one A B P ∧ TaggedAt M z one C E Q ∧ M.Equinum P Q

abbrev CommonMassBalance (M : ZFCModel.{0}) :=
  CommonMassBalanceAt M M.omega M.empty M.one

theorem dCommonMassBalanceAt (M : ZFCModel.{0}) (w z one x y u v : Nat) :
    M.D (fun e => CommonMassBalanceAt M (e w) (e z) (e one) (e x) (e y) (e u) (e v)) := by
  unfold CommonMassBalanceAt
  iterate 7 apply D.some
  have eq := D.equi M 1 0
  exact (D.atom M 6 (w+7)).both ((D.equal M 6 (z+7)).neg.both
    ((dFiniteAt M (w+7) 5).both ((dFiniteAt M (w+7) 4).both
    ((dFiniteAt M (w+7) 3).both ((dFiniteAt M (w+7) 2).both
    ((dTapeMass M 6 5 (x+7) (w+7) (z+7)).both ((dTapeMass M 6 4 (y+7) (w+7) (z+7)).both
    ((dTapeMass M 6 3 (u+7) (w+7) (z+7)).both ((dTapeMass M 6 2 (v+7) (w+7) (z+7)).both
    ((dTaggedAt M (z+7) (one+7) 5 4 1).both ((dTaggedAt M (z+7) (one+7) 3 2 0).both eq)))))))))))

theorem mass_balance_zero : CommonMassBalance M (M.ordered M.empty M.one) (M.ordered M.empty M.one)
    (M.ordered M.empty M.one) (M.ordered M.empty M.one) := by
  have fw := M.laws.infinity.1
  have zero := token_finite_nat fw.1
  have law : Tagged M M.empty M.empty M.empty := fun x => ⟨fun h => (M.laws.empty_spec x h).elim,
    fun h => h.elim (fun ⟨y,a,_⟩ => (M.laws.empty_spec y a).elim) (fun ⟨y,a,_⟩ => (M.laws.empty_spec y a).elim)⟩
  exact ⟨_,_,_,_,_,_,_,fw.2 _ fw.1,M.succ_ne _,zero,zero,zero,zero,
    tape_mass_zero _,tape_mass_zero _,tape_mass_zero _,tape_mass_zero _,law,law,token_equinum_refl _⟩

theorem two_mass_add_reprice {D code : M.obj}
    (Dw : M.mem D M.omega) (Dp : D ≠ M.empty)
    (valid : code = M.ordered M.empty M.one ∨ PositiveCode M M.omega M.empty code) :
    ∃ k P K X, M.mem k M.omega ∧ M.Product D k P ∧ M.Equinum P K ∧
      M.mem K M.omega ∧ K ≠ M.empty ∧ FiniteSet M X ∧ TapeMass M K X code := by
  have fw := M.laws.infinity.1
  obtain ⟨a,k,he,aw,kw,kp⟩ : ∃ a k, code = M.ordered a k ∧ M.mem a M.omega ∧
      M.mem k M.omega ∧ k ≠ M.empty := by
    rcases valid with z|h
    · exact ⟨_,_,z,fw.1,fw.2 _ fw.1,M.succ_ne _⟩
    · obtain ⟨r,hr⟩ := positive_code_radius h
      exact ⟨_,_,hr,r.numNat,r.denNat,r.denPos⟩
  obtain ⟨P,hP⟩ := M.cartesian D k
  obtain ⟨K,Kw,Ke⟩ := finite_radius_product Dw kw hP
  have Kp : K ≠ M.empty := by
    obtain ⟨u,hu⟩ := token_emem (token_positive_product hP Dp kp)
    obtain ⟨f,F,_,_⟩ := Ke
    exact nonempty_set (F.2 u hu).1
  obtain ⟨X,hX⟩ := M.cartesian a D
  obtain ⟨Y,hY⟩ := M.cartesian k D
  exact ⟨k,P,K,X,kw,hP,Ke,Kw,Kp,finite_product hX (token_finite_nat aw) (token_finite_nat Dw),
    a,k,he,aw,kw,kp,token_mass_scaled hX hY (token_equinum_refl _) (equinum_transitive (token_product_swap hY hP) Ke)⟩

theorem tape_mass_change_denom {D T code k P K : M.obj}
    (h : TapeMass M D T code) (f : FiniteSet M T) (kw : M.mem k M.omega)
    (p : M.Product D k P) (e : M.Equinum P K) :
    ∃ U, M.Product T k U ∧ FiniteSet M U ∧ TapeMass M K U code := by
  obtain ⟨U,hU⟩ := M.cartesian T k
  obtain ⟨a,b,he,aw,bw,b0,b⟩ := tape_mass_scale h p hU
  exact ⟨U,hU,finite_product hU f (token_finite_nat kw),a,_,he,aw,bw,b0,
    token_mass_rebase b (token_equinum_refl _) e⟩

theorem mass_balance_change_denom {x y u v D A B C E P Q k T K : M.obj}
    (kw : M.mem k M.omega) (hT : M.Product D k T) (TE : M.Equinum T K)
    (fA : FiniteSet M A) (fB : FiniteSet M B) (fC : FiniteSet M C) (fE : FiniteSet M E)
    (a : TapeMass M D A x) (b : TapeMass M D B y) (c : TapeMass M D C u) (e : TapeMass M D E v)
    (p : Tagged M A B P) (q : Tagged M C E Q) (eq : M.Equinum P Q) :
    ∃ A' B' C' E' P' Q', FiniteSet M A' ∧ FiniteSet M B' ∧ FiniteSet M C' ∧ FiniteSet M E' ∧
      TapeMass M K A' x ∧ TapeMass M K B' y ∧ TapeMass M K C' u ∧ TapeMass M K E' v ∧
      Tagged M A' B' P' ∧ Tagged M C' E' Q' ∧ M.Equinum P' Q' := by
  obtain ⟨A',a',fa,ma⟩ := tape_mass_change_denom a fA kw hT TE
  obtain ⟨B',b',fb,mb⟩ := tape_mass_change_denom b fB kw hT TE
  obtain ⟨C',c',fc,mc⟩ := tape_mass_change_denom c fC kw hT TE
  obtain ⟨E',e',fe,me⟩ := tape_mass_change_denom e fE kw hT TE
  obtain ⟨P',_,hp⟩ := finite_tagged_sum fa fb
  obtain ⟨Q',_,hq⟩ := finite_tagged_sum fc fe
  obtain ⟨PX,hPX⟩ := M.cartesian P k
  obtain ⟨QX,hQX⟩ := M.cartesian Q k
  exact ⟨A',B',C',E',P',Q',fa,fb,fc,fe,ma,mb,mc,me,hp,hq,
    equinum_transitive (token_equinum_symm (tagged_product_distribution p a' b' hPX hp))
      (equinum_transitive (product_equinum hPX hQX eq (token_equinum_refl _))
        (tagged_product_distribution q c' e' hQX hq))⟩

/-- A skipped selected row adds exactly zero, not a positive diagonal. -/
def BudgetUpdate (M : ZFCModel.{0}) (a q t : M.obj) : Prop :=
  BudgetStep M M.omega M.empty M.one a q t ∨ (q = M.ordered M.empty M.one ∧ t = a)

theorem zero_right_tag {A P : M.obj} (p : Tagged M A M.empty P) : M.Equinum P A := by
  apply tagged_partition_equinum p
  · exact fun x => ⟨Or.inl,fun h => h.elim id (fun e => (M.laws.empty_spec x e).elim)⟩
  · exact fun x _ h => M.laws.empty_spec x h

theorem tape_mass_budget_update {D A B P a b x : M.obj}
    (fa : FiniteSet M A) (fb : FiniteSet M B) (ha : TapeMass M D A a) (hb : TapeMass M D B b)
    (p : Tagged M A B P) (update : BudgetUpdate M a b x) : TapeMass M D P x := by
  rcases update with h|⟨q0,rfl⟩
  · exact tape_mass_budget_step fa fb ha hb p h
  · obtain ⟨c,d,eq,_,_,d0,m⟩ := hb
    have c0 := (ordered_inj (eq.symm.trans q0)).1
    have B0 := token_mass_zero_numerator d0 (c0 ▸ m)
    obtain ⟨u,v,h,uw,vw,v0,m⟩ := ha
    exact ⟨u,v,h,uw,vw,v0,token_mass_rebase m (token_equinum_symm (zero_right_tag (B0 ▸ p)))
      (token_equinum_refl _)⟩

end IU16410.DouchaMixed
