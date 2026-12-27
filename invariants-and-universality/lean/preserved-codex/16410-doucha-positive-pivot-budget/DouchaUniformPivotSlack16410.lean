import DouchaTokenBudgetFold16410

/-! Actually allocate epsilon/m in the model: each of the m original
rows owns an identical positive token block. The old selected total
is a separate block, all owned by the one pivot. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 55000000
set_option maxRecDepth 18000

namespace IU16410.DouchaMixed
open ZFCModel SINMetric DouchaRoster
variable {M : ZFCModel.{0}}

theorem token_product_swap {A B P Q : M.obj}
    (P' : M.Product A B P) (Q' : M.Product B A Q) : M.Equinum P Q := by
  let S (p q : M.obj) := ∃ a b, p = M.ordered a b ∧ q = M.ordered b a
  obtain ⟨r,H⟩ := M.relate P Q (M.env A)
    (fun e => ∃ a b, e 0 = M.ordered a b ∧ e 1 = M.ordered b a) (by sets16410)
  obtain ⟨s,K⟩ := M.relate Q P (M.env A)
    (fun e => ∃ a b, e 1 = M.ordered a b ∧ e 0 = M.ordered b a) (by sets16410)
  change M.Rel P Q r S at H
  change M.Rel Q P s (fun q p => S p q) at K
  exact antisymm
    (disjoint_codes H (fun x hx => by
      obtain ⟨a,b,aa,bb,rfl⟩ := (P' x).mp hx
      exact ⟨_,(Q' _).mpr ⟨b,a,bb,aa,rfl⟩,a,b,rfl,rfl⟩)
      (fun _ _ _ _ _ _ ⟨a,b,h,e⟩ ⟨a',b',h',e'⟩ => by
        obtain ⟨rfl,rfl⟩ := ordered_inj (e.symm.trans e'); exact h.trans h'.symm))
    (disjoint_codes K (fun y hy => by
      obtain ⟨b,a,bb,aa,rfl⟩ := (Q' y).mp hy
      exact ⟨_,(P' _).mpr ⟨a,b,aa,bb,rfl⟩,a,b,rfl,rfl⟩)
      (fun _ _ _ _ _ _ ⟨a,b,e,h⟩ ⟨a',b',e',h'⟩ => by
        obtain ⟨rfl,rfl⟩ := ordered_inj (e.symm.trans e'); exact h.trans h'.symm))

def PivotOwner (M : ZFCModel.{0}) (pivot z one i j : M.obj) : Prop :=
  (j = pivot ∧ ∃ x, i = M.ordered z x) ∨
    ∃ a b w, w = M.ordered a b ∧ i = M.ordered one w ∧ j = b

theorem dPivotOwner (M : ZFCModel.{0}) (pivot z one i j : Nat) :
    M.D (fun e => PivotOwner M (e pivot) (e z) (e one) (e i) (e j)) := by
  unfold PivotOwner
  sets16410

theorem pivot_token_owner {P A m V T i : M.obj}
    (im : M.mem i m)
    (Ap : A ≠ M.empty) (Vprod : M.Product A m V) (tagged : Tagged M P V T) :
    ∃ own, M.Map own T m ∧ M.Onto own T m ∧
      (∀ x, M.mem x P → M.atPair own (M.ordered M.empty x) i) ∧
      ∀ a j, M.mem a A → M.mem j m → M.atPair own (M.ordered M.one (M.ordered a j)) j := by
  obtain ⟨H,R⟩ := M.relate T m (push i (push M.empty (M.env M.one)))
    (fun e => PivotOwner M (e 2) (e 3) (e 4) (e 0) (e 1)) (dPivotOwner M 5 6 7 0 1)
  change M.Rel T m H (PivotOwner M i M.empty M.one) at R
  have unique {x j k : M.obj} (a : PivotOwner M i M.empty M.one x j)
      (b : PivotOwner M i M.empty M.one x k) : j = k := by
    rcases a with ⟨rfl,u,h⟩|⟨u,v,_,rfl,h,rfl⟩ <;> rcases b with ⟨p,w,h'⟩|⟨w,z,_,rfl,h',rfl⟩
    · exact p.symm
    · exact (M.succ_ne _ (ordered_inj (h.symm.trans h')).1.symm).elim
    · exact (M.succ_ne _ (ordered_inj (h.symm.trans h')).1).elim
    · exact (ordered_inj (ordered_inj (h.symm.trans h')).2).2
  obtain ⟨M',read⟩ := R.map (fun x xt => by
    rcases (tagged _).mp xt with ⟨a,_,rfl⟩|⟨v,va,rfl⟩
    · exact ⟨i,im,.inl ⟨rfl,a,rfl⟩,fun j _ jr => unique jr (.inl ⟨rfl,a,rfl⟩)⟩
    · obtain ⟨a,b,_,bm,rfl⟩ := (Vprod _).mp va
      exact ⟨b,bm,.inr ⟨a,b,_,rfl,rfl,rfl⟩,fun j _ jr => unique jr (.inr ⟨a,b,_,rfl,rfl,rfl⟩)⟩)
  have onPivot (x : M.obj) (xp : M.mem x P) : M.atPair H (M.ordered M.empty x) i := by
    have xt := (tagged _).mpr (.inl ⟨x,xp,rfl⟩)
    have e := unique (read _ xt) (.inl ⟨rfl,x,rfl⟩)
    exact e ▸ (M'.2 _ xt).2
  have onUniform (a j : M.obj) (aa : M.mem a A) (jm : M.mem j m) :
      M.atPair H (M.ordered M.one (M.ordered a j)) j := by
    have xt := (tagged _).mpr (.inr ⟨_,(Vprod _).mpr ⟨a,j,aa,jm,rfl⟩,rfl⟩)
    have e := unique (read _ xt) (.inr ⟨a,j,_,rfl,rfl,rfl⟩)
    exact Eq.mp (congrArg (M.atPair H (M.ordered M.one (M.ordered a j))) e) (M'.2 _ xt).2
  obtain ⟨a,aa⟩ := token_emem Ap
  exact ⟨H,M',fun j jm => ⟨_,(tagged _).mpr (.inr ⟨_,(Vprod _).mpr ⟨a,j,aa,jm,rfl⟩,rfl⟩),
    map_at M' (onUniform _ _ aa jm)⟩,onPivot,onUniform⟩

theorem pivot_block_embeds_fiber {P V T i own X : M.obj}
    (Tg : Tagged M P V T) (fiber : TokenFiber M T own i X)
    (onPivot : ∀ x, M.mem x P → M.atPair own (M.ordered M.empty x) i) :
    M.AtMost P X := by
  obtain ⟨f,r⟩ := M.relate P X (M.env M.empty)
    (fun e => e 1 = M.ordered (e 2) (e 0)) (by sets16410)
  change M.Rel P X f (fun x y => y = M.ordered M.empty x) at r
  exact disjoint_codes r (fun x xp =>
    ⟨_,(fiber _).mpr ⟨(Tg _).mpr (.inl ⟨x,xp,rfl⟩),onPivot _ xp⟩,rfl⟩)
    (fun x y z _ _ _ eq eq' => (ordered_inj (eq.symm.trans eq')).2)

theorem uniform_fiber_equivalent {P A m V T i own j X : M.obj}
    (M' : M.Map own T m) (Vprod : M.Product A m V) (Tg : Tagged M P V T)
    (onPivot : ∀ x, M.mem x P → M.atPair own (M.ordered M.empty x) i)
    (onUniform : ∀ a j, M.mem a A → M.mem j m → M.atPair own (M.ordered M.one (M.ordered a j)) j)
    (jm : M.mem j m) (neq : j ≠ i) (fiber : TokenFiber M T own j X) :
    M.Equinum A X := by
  let codes (a x : M.obj) := x = M.ordered M.one (M.ordered a j)
  have read (x : M.obj) : M.mem x X ↔ ∃ a, M.mem a A ∧ codes a x := by
    constructor
    · intro hx
      obtain ⟨xt,r⟩ := (fiber x).mp hx
      rcases (Tg _).mp xt with ⟨p,hp,rfl⟩|⟨v,hv,rfl⟩
      · exact (neq ((map_at M' r).symm.trans (map_at M' (onPivot p hp)))).elim
      · obtain ⟨a,b,aa,bm,rfl⟩ := (Vprod v).mp hv
        have e := (map_at M' r).symm.trans (map_at M' (onUniform _ _ aa bm))
        exact ⟨a,aa,e.symm ▸ rfl⟩
    · rintro ⟨a,aa,rfl⟩
      exact (fiber _).mpr ⟨(Tg _).mpr (.inr ⟨_,(Vprod _).mpr ⟨a,j,aa,jm,rfl⟩,rfl⟩),
        onUniform _ _ aa jm⟩
  obtain ⟨f,F⟩ := M.relate A X (push M.one (M.env j))
    (fun e => ∃ u, u = M.ordered (e 0) (e 3) ∧ e 1 = M.ordered (e 2) u) (by sets16410)
  obtain ⟨g,G⟩ := M.relate X A (push M.one (M.env j))
    (fun e => ∃ u, u = M.ordered (e 1) (e 3) ∧ e 0 = M.ordered (e 2) u) (by sets16410)
  change M.Rel A X f (fun a x => ∃ u, u = M.ordered a j ∧ x = M.ordered M.one u) at F
  change M.Rel X A g (fun x a => ∃ u, u = M.ordered a j ∧ x = M.ordered M.one u) at G
  exact antisymm
    (disjoint_codes F (fun a aa => ⟨_,(read _).mpr ⟨a,aa,rfl⟩,_,rfl,rfl⟩)
      (fun _ _ _ _ _ _ ⟨_,rfl,h⟩ ⟨_,rfl,k⟩ => (ordered_inj (ordered_inj (h.symm.trans k)).2).1))
    (disjoint_codes G (fun x hx => by obtain ⟨a,aa,e⟩ := (read _).mp hx; exact ⟨a,aa,_,rfl,e⟩)
      (fun _ _ _ _ _ _ ⟨_,rfl,h⟩ ⟨_,rfl,k⟩ => h.trans k.symm))

structure UniformPivotSlack (M : ZFCModel.{0}) (old eps summed share : Radius M)
    (m i denom T own : M.obj) : Prop where
  denomNat : M.mem denom M.omega
  denomPos : denom ≠ M.empty
  finite : FiniteSet M T
  owner : M.Map own T m
  onto : M.Onto own T m
  exactSum : old.sum eps summed
  epsilonDivision : ∃ E, M.Product eps.den m E ∧ M.Equinum E share.den ∧ share.num = eps.num
  total : TokenMass M T denom summed.num summed.den
  pivotDominates : ∀ A q, TokenFiber M T own i A → TokenMass M A denom q.num q.den → old.le q
  equalShare : ∀ j A q, M.mem j m → j ≠ i → TokenFiber M T own j A →
    TokenMass M A denom q.num q.den → q.le share ∧ share.le q

/-- Genuine epsilon/m allocation in the model, with a nonempty positive
row fibre even for a row of exactly zero distance. -/
theorem uniform_pivot_slack {old eps summed : Radius M} {m i : M.obj}
    (hm : M.mem m M.omega) (im : M.mem i m) (sum : old.sum eps summed) :
    ∃ (share : Radius M) (denom T own : M.obj), UniformPivotSlack M old eps summed share m i denom T own := by
  obtain ⟨L,R,J,K,hL,hR,hJ,hK,eJ,eK⟩ := radius_sum_costSum old eps summed sum
  have mPos := nonempty_set im
  obtain ⟨E,hE⟩ := M.cartesian eps.den m
  obtain ⟨es,esw,esEq⟩ := finite_radius_product eps.denNat hm hE
  have esP : es ≠ M.empty := by
    obtain ⟨x,hx⟩ := token_emem (token_positive_product hE eps.denPos mPos)
    obtain ⟨f,fm,_,_⟩ := esEq
    exact nonempty_set (fm.2 _ hx).1
  let share : Radius M := ⟨eps.num,es,eps.numNat,esw,eps.numPos,esP⟩
  obtain ⟨P,hP⟩ := M.cartesian L m
  obtain ⟨V,hV⟩ := M.cartesian R m
  obtain ⟨K',hK'⟩ := M.cartesian K m
  have fL := finite_radius_product old.numNat eps.denNat hL
  have fR := finite_radius_product eps.numNat old.denNat hR
  have fK := finite_radius_product old.denNat eps.denNat hK
  obtain ⟨den,dw,de⟩ := finite_product hK' fK (token_finite_nat hm)
  have dp : den ≠ M.empty := by
    obtain ⟨x,hx⟩ := token_emem (token_positive_product hK' (token_positive_product hK old.denPos eps.denPos) mPos)
    obtain ⟨f,fm,_,_⟩ := de
    exact nonempty_set (fm.2 _ hx).1
  obtain ⟨T,finite,tag⟩ := finite_tagged_sum (finite_product hP fL (token_finite_nat hm)) (finite_product hV fR (token_finite_nat hm))
  obtain ⟨own,O,onto,onPivot,onUniform⟩ := pivot_token_owner im
    (token_positive_product hR eps.numPos old.denPos) hV tag
  obtain ⟨SN,hSN⟩ := M.cartesian summed.num m
  obtain ⟨SD,hSD⟩ := M.cartesian summed.den m
  obtain ⟨Jm,hJm⟩ := M.cartesian J m
  have sumNum := equinum_transitive (product_equinum hSN hJm (token_equinum_symm eJ) (token_equinum_refl _))
    (tagged_product_distribution hJ hP hV hJm tag)
  have sumDen := equinum_transitive (product_equinum hSD hK' (token_equinum_symm eK) (token_equinum_refl _)) de
  have total := token_mass_scaled hSN hSD sumNum sumDen
  obtain ⟨LE,hLE⟩ := M.cartesian old.num E
  obtain ⟨KE,hKE⟩ := M.cartesian old.den E
  have pivotMass := token_mass_scaled hLE hKE
    (token_equinum_symm (product_associate hL hE hP hLE))
    (equinum_transitive (token_equinum_symm (product_associate hK hE hK' hKE)) de)
  have shareMass : TokenMass M R den share.num share.den := by
    obtain ⟨num,hnum⟩ := M.cartesian eps.num old.den
    obtain ⟨d,h⟩ := M.cartesian es old.den
    obtain ⟨rev,hrev⟩ := M.cartesian E old.den
    have denEq := equinum_transitive (product_equinum h hrev (token_equinum_symm esEq) (token_equinum_refl _))
      (equinum_transitive (token_product_swap hrev hKE)
       (equinum_transitive (token_equinum_symm (product_associate hK hE hK' hKE)) de))
    exact token_mass_scaled hnum h (product_equinum hnum hR (token_equinum_refl _) (token_equinum_refl _)) denEq
  refine ⟨share,den,T,own,dw,dp,finite,O,onto,sum,⟨E,hE,esEq,rfl⟩,total,?_,?_⟩
  · intro A q fiber mass
    exact token_mass_monotone dw dp pivotMass mass (pivot_block_embeds_fiber tag fiber onPivot)
  · intro j A q jm neq fiber mass
    have rigid := uniform_fiber_equivalent O hV tag onPivot onUniform jm neq fiber
    exact ⟨token_mass_monotone dw dp mass shareMass (sym_bound rigid),
      token_mass_monotone dw dp shareMass mass (small_of_equinum rigid)⟩

end IU16410.DouchaMixed
