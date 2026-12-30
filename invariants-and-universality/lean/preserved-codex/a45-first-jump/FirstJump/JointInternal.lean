import FirstJump.HitInternal
import RR.ModelExhaust

/-! Two-cylinder density in an arbitrary model. We charge one dyadic
unit each for the outer exceptional set, for the inner exceptional
fibres, and for the open regularity error together with any null set.
No internal or external choice function of the inner codes is used. -/

open IU16410 IU823FO IU821FO IU8111 IU8114 RR.Internal RR.Internal.Reading
open RR.Internal.Listing.Lottery
open FirstJump.BoundInternal
noncomputable section
namespace FirstJump.JointInternal
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 2600000
set_option maxRecDepth 5000
local instance : Std.Associative (@plus M) := ⟨add_assoc⟩
local instance : Std.Commutative (@plus M) := ⟨comm⟩

variable {P Q T : Real M → Prop} {x y U W E : Real M} {m k n a b j : N M}

theorem rect_lower (x y : Real M) (hm : m ≤ n) (hk : k ≤ n) :
    pow (ev n) ≤ stretch (size (rectangle x y m k) (ev n)) (plus m k) := by
  have h := HitInternal.rows_lower (rectR x y m k) (rectL x y hm hk)
    (blockR (univR M) x m) (blockL (univL n) x hm) hk
    (fun r t => ⟨y,fun s l => ⟨r,s,rfl,t.1,l⟩⟩)
  rw [comm m k,stretch_assoc]
  apply ll _ (stretch_mono m h)
  change pow (ev n) ≤ stretch (stretch (amt universeSet x m n) n) m
  rw [stretch_swap,block_size x hm]
  exact .inl (stretch_assoc 1 n n)

private theorem cover_size (d : Region M P) (e : Region M Q) (f : Region M T) (n : N M)
    (h : ∀ x, P x → Q x ∨ T x) : size P n ≤ plus (size Q n) (size T n) := by
  apply union_count (size_card d n) (size_card e n) (size_card f n)
    (slice_local e _) (slice_local f _)
  rintro _ ⟨r,rfl,u⟩
  exact (h r u).imp (fun s => ⟨r,rfl,s⟩) (fun t => ⟨r,rfl,t⟩)

private theorem three_units {l h p : N M} (pos : 0 < p)
    (full : p ≤ plus l h)
    (small : stretch h (S (S b)) ≤ plus p (plus p p)) :
    ¬ Ratio true b l p := by
  intro e
  change plus (stretch l b) p ≤ stretch p b at e
  have u := ll e (stretch_mono b full)
  rw [stretch_add] at u
  have w := drop_add u
  rw [stretch_s,stretch_s] at small
  have v := ll (sum_mono (sum_mono w w) (sum_mono w w)) small
  rw [comm p (plus p p)] at v
  have r := strictR p pos
  rw [p0] at r
  exact nlt (drop_add v) r

private theorem later_ratio (l : n ≤ j)
    (q : Ratio true b (stretch (size (leftIn U n) n) a) (pow n)) :
    Ratio true b (stretch (size (leftIn U n) j) a) (pow j) := by
  obtain ⟨t,rfl⟩ := apart l
  rw [size_scale (leftR _ _) (leftL _ _),stretch_swap,show pow (plus n t) =
    stretch (pow n) t from stretch_assoc 1 n t]
  exact scale q (refl _)

/-- Control on the joint count for every decreasing family whose limiting
set misses all pairs of successful tapes. -/
private theorem two_rows {D : N M → Real M → Prop} (d : Shrinking D)
    (outer : BudgetOn U x m b 1) (ma : m ≤ a) (ka : k ≤ a)
    (sub : ∀ n, a ≤ n → ∀ r s, D n (join r s) → Agree x r m ∧ Agree y s k)
    (inner : ∀ r, ¬OpenAt U 0 r → ∃ V, ¬Cut true V b y k ∧
      ∀ s, ¬OpenAt V 0 s → ∃ n, ¬D n (join r s)) :
    ∃ n, a ≤ n ∧ stretch (size (D n) (ev n)) (plus (plus m k) b) ≤
      plus (pow (ev n)) (pow (ev n)) := by
  let H := Heavy D (plus k b)
  have hd : Shrinking H := d.heavy _
  have hs (n) (l : a ≤ n) (r) (h : H n r) : Agree x r m := by
    apply Classical.byContradiction; intro z
    apply h
    rw [size_false (P:=fiber (D n) r) (fun s t => z (sub n l r s t).1),zero_stretch]
    exact zle _
  have good (r) (t : ¬OpenAt U 0 r) : ∃ n, ¬H n r := by
    obtain ⟨V,g,f⟩ := inner r t
    obtain ⟨n,_,e⟩ := small_of_core (d.row r) (budget_of_cut g) a
      (fun n l s v => (sub n l r s v).2) f
    rw [comm b k] at e
    exact ⟨n,fun v => v e⟩
  obtain ⟨n,l,u⟩ := small_of_core hd outer a hs good
  have p := ll ma l
  have q := ll ka l
  have hn : stretch (size (D n) (ev n)) (plus (plus (plus k b) m) 0) ≤
      stretch (plus (pow 0) 1) (ev n) := by
    apply charge_rows (d.reg _) ((d.loc n).upward (leP _ _))
      (blockR (univR M) x m) (blockL (univL n) x p) (hd.reg _) (hd.loc n)
      (fun r s t => ⟨(sub _ l r s t).1,trivial⟩)
      (fun r => word_price (fiberR (d.reg _) _) q (fun s t => (sub _ l r s t).2))
      (fun _ t => not_not.mp t) (.inl (block_size _ p))
    rwa [p0]
  rw [p0,show plus (plus k b) m = plus (plus m k) b by ac_rfl,
    show pow (0 : N M) = 1 from stretch_zero 1,stretch_add] at hn
  exact ⟨n,l,hn⟩

/-- The finite bad set comes from a single fixed stage of the final
open complement. Removing the progressively revealed regularity error
gives decreasing clopen approximations to its surviving part. -/
private def debt (P : Real M → Prop) (a : N M) (E : Real M) (j n : N M) (z : Real M) :=
  (a ≤ n → P z) ∧ ¬stage E j n z

private theorem shrinking_debt (p : Region M P) (u : Local a P) (E : Real M) (j : N M) :
    Shrinking (debt P a E j) := by
  constructor
  · exact fun n z => (((Num.const _).le n).imp (p z)).and
      (stageD (RV.const _) (Num.const _) n z).neg
  · exact fun _ x y h v =>
      ⟨fun l => u x y (h.mono l) (v.1 l),(stageL _ _ _).neg _ _ h v.2⟩
  exact fun _ _ h _ w =>
    ⟨fun l => w.1 (ll l h),fun v => w.2 (stage_mono h _ v)⟩

private theorem rect_components {r s : Real M} (e : rectangle x y m k (join r s)) :
    Agree x r m ∧ Agree y s k := by
  obtain ⟨a,v,h,t⟩ := e
  obtain ⟨rfl,rfl⟩ := join_inj h
  exact t

private theorem dense_from_errors (outer : BudgetOn U x m (S (S b)) 1)
    (cost : Bound E (plus (plus m k) (S (S b))))
    (inner : ∀ r, ¬OpenAt U 0 r → ∃ V, ¬Cut true V (S (S b)) y k ∧
      ∀ s, ¬OpenAt V 0 s → rectangle x y m k (join r s) → OpenAt W 0 (join r s) →
        OpenAt E (plus (plus m k) (S (S b))) (join r s)) :
    HitInternal.Dense W b (plus m k) := by
  intro N _ failure
  let B := S (S b)
  let j := plus (plus m k) B
  let a := plus N (ev (plus m k))
  let P := fun z => rectangle x y m k z ∧ stage W 0 N z
  have ma : m ≤ a := ll (leP _ _) (ll (leP _ _) (leQ _ _))
  have ka : k ≤ a := ll (leQ _ _) (ll (leP _ _) (leQ _ _))
  have p : Region M P := fun z => (rectR x y m k z).and (stageR _ _ _ z)
  have t : Local a P := fun z w u d =>
    ⟨rectL x y (leP m k) (leQ m k) _ _ (u.mono (leQ _ _)) d.1,
      stageL _ _ _ _ _ (u.mono (leP _ _)) d.2⟩
  let D := debt P a E j
  have d : Shrinking D := shrinking_debt p t _ _
  have sub (n) (h : a ≤ n) (r s) (v : D n (join r s)) : Agree x r m ∧ Agree y s k :=
    rect_components (v.1 h).1
  have live (r) (hr : ¬OpenAt U 0 r) :
      ∃ V, ¬Cut true V B y k ∧ ∀ s, ¬OpenAt V 0 s → ∃ n, ¬D n (join r s) := by
    obtain ⟨V,l,g⟩ := inner r hr
    refine ⟨V,l,fun s hs => not_forall.mp ?_⟩
    intro all
    obtain ⟨u,h⟩ := (all a).1 (refl a)
    obtain ⟨n,hn⟩ := (covered _ _ _).mp (g s hs u (stage_open _ h))
    exact (all n).2 hn
  obtain ⟨n,h,q⟩ := two_rows d outer ma ka sub live
  have q' : stretch (size P (ev n)) j ≤ plus (pow (ev n)) (plus (pow (ev n)) (pow (ev n))) := by
    have z := cover_size p (stageR E j (ev n)) (d.reg n) (ev n) (by
      intro v hv
      by_cases l : stage E j n v
      · exact Or.inl (stage_mono (leP _ _) _ l)
      exact Or.inr ⟨fun _ => hv,l⟩)
    apply ll (stretch_mono _ z)
    rw [stretch_add]
    exact sum_mono ((bound_iff _ _).mp cost _) q
  have cover := cover_size (rectR x y m k) (leftR W N) p (ev n)
    (fun z hz => (Classical.em (stage W 0 N z)).symm.imp_right (fun l => ⟨hz,l⟩))
  have full := ll (rect_lower x y (ll ma h) (ll ka h)) (stretch_mono (plus m k) cover)
  rw [stretch_add] at full
  unfold j at q'
  rw [stretch_assoc] at q'
  exact three_units (pow_pos _) full q'
    (later_ratio (ll (leP _ _) (ll h (leP _ _))) failure)

/-- The regularity error and an arbitrary additional null exception are
covered together. The inner code is existential separately in each row. -/
theorem core_budget (ad : AD M) (dp : Region M P)
    (null : ∀ j, Thin (fun z => ¬Q z) j)
    (outer : BudgetOn U x m (S (S b)) 1)
    (inner : ∀ r, ¬OpenAt U 0 r → ∃ V, ¬Cut true V (S (S b)) y k ∧
      ∀ s, ¬OpenAt V 0 s → Q (join r s) → P (join r s)) :
    ∃ W, HitInternal.Dense W b (plus m k) ∧
      ∀ z, ¬OpenAt W 0 z → rectangle x y m k z ∧ P z ∧ Q z := by
  let j := plus (plus m k) (S (S b))
  obtain ⟨F,C,c,e⟩ := open_rows (P:=fun _ z => ¬(rectangle x y m k z ∧ P z)) ad
    (fun _ z => ((rectR _ _ _ _ z).and (dp z)).neg) (S j)
  obtain ⟨E,g,s⟩ := c.either (null (S j))
  obtain ⟨W,h⟩ := solo_open (P:=fun z => OpenAt E j z ∨ OpenAt C 0 z)
    (fun z => (openR _ _ z).or (openR _ _ z)) ((openO _ _).either (openO _ _))
  have off (z) (v : ¬OpenAt E j z) : ¬OpenAt F 0 z ∧ Q z :=
    ⟨fun a => v (s z (.inl a)),not_not.mp (fun a => v (s z (.inr a)))⟩
  refine ⟨W,dense_from_errors (y:=y) outer g ?_,?_⟩
  · intro r hr
    obtain ⟨V,v,f⟩ := inner r hr
    refine ⟨V,v,fun t l a w => ?_⟩
    apply Classical.byContradiction; intro z
    obtain ⟨m,u⟩ := off _ z
    exact (e _ m 0).mpr (((h _).mp w).resolve_left z) ⟨a,f t l u⟩
  intro z nz
  obtain ⟨v,r⟩ := off z (fun a => nz ((h z).mpr (.inl a)))
  have a : rectangle x y m k z ∧ P z :=
    not_not.mp (fun t => nz ((h z).mpr (.inr ((e z v 0).mp t))))
  exact ⟨a.1,a.2,r⟩

theorem core (ad : AD M) (dp : Region M P)
    (null : ∀ j, Thin (fun z => ¬Q z) j)
    (outer : ¬Cut true U (S (S b)) x m)
    (inner : ∀ r, ¬OpenAt U 0 r → ∃ V, ¬Cut true V (S (S b)) y k ∧
      ∀ s, ¬OpenAt V 0 s → P (join r s)) :
    ∃ W, HitInternal.Dense W b (plus m k) ∧
      ∀ z, ¬OpenAt W 0 z → rectangle x y m k z ∧ P z ∧ Q z := by
  apply core_budget ad dp null (budget_of_cut outer)
  intro r h
  obtain ⟨V,v,g⟩ := inner r h
  exact ⟨V,v,fun s hs _ => g s hs⟩

theorem core_skew {w : N M} (ad : AD M) (dp : Region M P)
    (null : ∀ j, Thin (fun z => ¬Q z) j)
    (outer : ¬Cut true U (plus (S (S b)) w) x m)
    (inner : ∀ r, ¬OpenAt U 0 r → ∃ V, ¬Cut true V (S (S b)) y k ∧
      ∀ s, ¬OpenAt V 0 s → Q (join r s) → P (join r s)) :
    ∃ W, HitInternal.Dense W b (plus m k) ∧
      ∀ z, ¬OpenAt W 0 z → rectangle x y m k z ∧ P z ∧ Q z := by
  refine core_budget ad dp null ?_ inner
  intro n l
  have h := budget_of_cut outer _ l
  rw [show plus (plus (S (S b)) w) m = plus (plus (S (S b)) m) w by ac_rfl,
    stretch_assoc _ (plus (S (S b)) m)] at h
  exact ll (stretch_ge w _) h

private def lift (P : Real M → Prop) (z : Real M) :=
  ∃ r s, z = join r s ∧ P r

private theorem lift_local (l : Local n P) : Local (ev n) (lift P) := by
  rintro _ z h ⟨r,s,rfl,v⟩
  obtain ⟨a,b,rfl⟩ := split_exists z
  exact ⟨_,_,rfl,l _ _ (Shift.Energy.agree_parts h).1 v⟩

open RR.Internal.Listing.Lottery.Shift.Energy
private theorem lift_count (p : Region M P) (l : Local n P) (v : Region M (lift P)) :
    size (lift P) (ev n) ≤ stretch (size P n) n := by
  have e : Region M (fun _ => False) := fun _ => IU823FO.D.no _
  have t : Local (M:=M) n (fun _ => False) := fun _ _ _ h => h
  have z := row_sum (k:=0) (b:=0) v (lift_local l) p l e t (by
    intro x
    rw [stretch_zero]
    by_cases h : P x
    · rw [show ind P x = 1 from ite_eq_left h]
      exact ll (size_le (fiberR v x) n) (leP _ _)
    rw [size_false (P:=fiber (lift P) x) (by
      rintro y ⟨a,s,q,r⟩
      exact h ((join_inj q).1.symm ▸ r))]
    exact zle _)
  rw [stretch_zero,size_false (fun _ h => h),zero_stretch,zero_stretch,p0] at z
  exact z

private theorem lift_thin (h : Thin P b) : Thin (lift P) b := by
  obtain ⟨E,d,c⟩ := h
  let A := fun n => lift (stage E b n)
  have a : ChoiceDef M A := by
    intro Γ B i z u v
    apply IU823FO.D.exR
    apply IU823FO.D.exR
    let r := (RV.view (V.last B)).up
    let s := RV.view (V.last B.up)
    exact (Representation.eqD v.up.up (r.join s)).and
      (stageD (RV.const _) (Num.const _) u.up.up r)
  have l (n) : Local (ev n) (A n) := lift_local (stageL _ _ _)
  have w : Shift.nested A := by
    rintro m n u z ⟨r,s,h,g⟩
    exact ⟨r,s,h,stage_mono u _ g⟩
  have thin (n) : Thin (A n) b := by
    have r : Region M (A n) := fun x => a (Num.const n) x
    apply clopen_thin r (l n)
    apply ll (stretch_mono _ (lift_count (stageR _ _ _) (stageL _ _ _) r))
    rw [stretch_swap]
    exact ll (stretch_mono n ((bound_iff _ _).mp d _)) (.inl (stretch_assoc 1 n n).symm)
  apply (Shift.union_price a w (fun n => (l n).overt) thin).sub
  rintro z ⟨r,s,h,v⟩
  obtain ⟨n,u⟩ := (covered _ _ _).mp (c r v)
  exact ⟨n,r,s,h,u⟩

/-- Pulling an exceptional set on r back along (r ⊕ t) ⊕ s preserves
every one of its dyadic bounds, even for a nonstandard exponent. -/
theorem thin_rho (h : Thin P b) : Thin (fun z => P (HitInternal.rho z)) b := by
  apply (lift_thin (lift_thin h)).sub
  intro z t
  obtain ⟨R,s,rfl⟩ := split_exists z
  obtain ⟨r,w,rfl⟩ := split_exists R
  rw [HitInternal.rho_join] at t
  exact ⟨_,_,rfl,_,_,rfl,t⟩

variable {F : Real M → Real M} {f : Real M} {e w : N M}

/-- The dense closed core directly in the format required by the
matching-selector theorem. No continuity is assumed at exceptional points. -/
theorem good (ad : AD M) (d : MapD F)
    (ct : ∀ h, Thin (fun r => ¬HitInternal.ContinuousAt F r) h)
    (outer : ¬Cut true U (plus (S (S b)) w) x m)
    (inner : ∀ r t, ¬OpenAt U 0 (join r t) → ∃ V, ¬Cut true V (S (S b)) y k ∧
      ∀ s, ¬OpenAt V 0 s →
        SimulationInternal.nested f e a j (join (join (join r t) s) (F r))) :
    ∃ W, HitInternal.Dense W b (plus (lo (Cyl x m)) (lo (Cyl y k))) ∧
      HitInternal.Good F W f e a (Cyl x m) (Cyl y k) j := by
  let Q := fun z => HitInternal.ContinuousAt F (HitInternal.rho z)
  have null : ∀ h, Thin (fun z => ¬Q z) h :=
    fun h => thin_rho (P:=fun r => ¬HitInternal.ContinuousAt F r) (ct h)
  have rows (R) (l : ¬OpenAt U 0 R) : ∃ V, ¬Cut true V (S (S b)) y k ∧
      ∀ s, ¬OpenAt V 0 s → Q (join R s) →
        HitInternal.ContinuousAt F (HitInternal.rho (join R s)) ∧
        SimulationInternal.nested f e a j (join (join R s) (F (HitInternal.rho (join R s)))) := by
    obtain ⟨r,t,rfl⟩ := split_exists R
    obtain ⟨V,l,g⟩ := inner r t l
    refine ⟨V,l,fun s h z => ⟨z,?_⟩⟩
    rw [HitInternal.rho_join]
    exact g s h
  obtain ⟨W,v,g⟩ := core_skew (P:=fun z =>
    HitInternal.ContinuousAt F (HitInternal.rho z) ∧
      SimulationInternal.nested f e a j (join z (F (HitInternal.rho z))))
    (Q:=Q) (k:=k) (y:=y) ad (HitInternal.successR d f e a j) null outer rows
  refine ⟨W,by rw [Cyl,Cyl,lo_tab,lo_tab]; exact v,fun r t s h => ?_⟩
  obtain ⟨l,⟨q,u⟩,_⟩ := g _ h
  obtain ⟨p,c⟩ := rect_components l
  rw [HitInternal.rho_join] at q u
  exact ⟨(own _ _).transfer (by rw [Cyl,lo_tab]; exact p),
    (own _ _).transfer (by rw [Cyl,lo_tab]; exact c),q,u⟩

end FirstJump.JointInternal
