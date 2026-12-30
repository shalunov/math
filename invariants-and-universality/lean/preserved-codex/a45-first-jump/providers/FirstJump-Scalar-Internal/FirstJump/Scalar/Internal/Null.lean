import FirstJump.Scalar.Internal.Density
import FirstJump.Scalar.Internal.Minimum
import RR.ModelInner

/-! Atomlessness and dyadic exceptions for the scalar laws. -/
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace FirstJump.Scalar.Internal
universe u
variable {M : Model.{u}}
open Classical RR.Internal.Rounding RR.Internal.Energy RR.Internal.Cubical
set_option maxHeartbeats 5000000
set_option maxRecDepth 6000
variable {Γ : Type u} {A : Ctx M Γ} {i j k l : Γ → N M}
variable {a b c d e f g h m n p q r s t x y z u₀ v₀ : N M}
variable {X Y Z R T W V U : Real M}

variable {B : Real M} {j₀ : N M}

def Interior (X : Real M) := ∃ n, 0 < rank X n ∧ S (rank X n) < pow n
def Band (Y : Real M) (n : N M) (W : Real M) :=
  rank Y n ≤ S (S (rank W n)) ∧ rank W n ≤ S (S (rank Y n))

theorem bandR (Y : Real M) (n : N M) : Region M (Band Y n) := fun w =>
  ((Num.const _).le (rankD w (Num.const _)).s.s).and
    ((rankD w (Num.const _)).le (Num.const _))

theorem cell_near (u : Cell R T X Y n) (v : Cell R T X W n) :
    rank Y n ≤ S (S (rank W n)) := by
  let q := quarter (pow n)
  have h := quarter_pos (pow_pos n)
  have w := succ_width (rank_bound X n) (.inr (rank_bound R n)) (.inr (rank_bound T n))
  have p : five q ⊞ q < quad q ⊞ quad q := by
    rw [five,add_assoc]
    have s := strictR (q ⊞ q) (tll h (leP q q))
    rw [p0] at s
    exact strictR _ s
  apply ltS.mp
  apply (split_lt _ _).resolve_right
  intro r
  have k := times_mono r (scale (pow n))
  rw [succ_mul (S (S _)),succ_mul (S _),add_assoc] at k
  exact nlt (ll k (ll (ll u.2 w) (monoL _ v.1))) (strictR _ p)

theorem band_size (Y : Real M) (n : N M) : size (Band Y n) n ≤ S (quad 1) := by
  let y := rank Y n
  let f := fun z => S (S z) ∸ y
  have e {z : N M} (v : Ranks (Band Y n) n z) : y ⊞ f z = S (S z) := by
    obtain ⟨W,k,rfl⟩ := v
    exact restore k.1
  have d : Inside f := graph_exists ((Num.norm (V.root M)).s.s.cut (Num.const _))
  apply (ranks_card (bandR Y n) n).le (RR.Internal.Listing.segment_card _) d
  · intro z v
    apply ltS.mpr
    apply strip_add (a:=y)
    rw [e v]
    obtain ⟨W,k,rfl⟩ := v
    exact ll (monoS (monoS k.2)) (.inl (by unfold y; simp only [plus_one,quad];ac_rfl))
  intro i j u v h
  exact injS (injS ((e u).symm.trans ((congrArg (plus y) h).trans (e v))))

theorem inner_pos (a : 0 < b) (h : S b < d) : 0 < innerWeight d b := by
  apply positive_times a
  apply (split_lt _ _).resolve_right
  intro u
  exact nlt ((cut_le _ _).mp (anti u (zle _))) h

theorem atom_arith (v : 0 < d) (r : 0 < a) (p : 0 < b)
    (u : b ⊠ (a ⊠ a) ≤ x) (l : x ⊠ m ≤ scale (d ⊠ a) ⊠ y)
    (t : scale d ⊠ y ⊠ q ≤ a) :
    m ⊠ q ≤ (d ⊠ a) ⊠ (d ⊠ a) := by
  have k := times_mono (ll (times_mono u _) l) q
  rw [scale_scale] at k
  have e := times_mono t (a ⊠ a ⊠ a)
  have w : a ≤ b ⊠ d ⊠ d ⊠ a := by
    have z : 1 ≤ b ⊠ d ⊠ d := Sle.mpr (positive_times (positive_times p v) v)
    exact ll (.inl (unit_times _).symm) (times_mono z _)
  have i : a ≤ b ⊠ (d ⊠ d) ⊠ a := by rw [← assoc_mul];exact w
  apply strip_mul (positive_times p (positive_times r r))
  have s := times_mono i (a ⊠ a ⊠ a)
  exact ll (.inl (by ac_rfl)) (ll k (ll (.inl (by ac_rfl))
    (ll e (ll s (.inl (by ac_rfl))))))

def Shield (X Y : Real M) (k t : N M) :=
  Bound (finiteOpen t) k ∧ ∀ r, Graph (evenTape r) (oddTape r) X Y → OpenAt (finiteOpen t) k r

theorem atom_mask (v : Interior X) (Y : Real M) (k : N M) : ∃ t, Shield X Y k t := by
  obtain ⟨n,u,w⟩ := v
  let t := scale (pow n) ⊠ S (quad 1) ⊠ pow k
  let m := n ⊞ t
  let F := ForceOne X (Band Y m) m
  have l := marginal_count (bandR Y m) X m
  have e := weight_grow X n t
  rw [pow_add] at e
  have b := times_mono (mul_le (refl (scale (pow n))) (band_size Y m)) (pow k)
  have g := ll b (.inr (depth_large t))
  rw [show pow m = pow n ⊠ pow t from pow_add _ _] at l
  have p := atom_arith (pow_pos n) (pow_pos t) (inner_pos u w) e l g
  have a : stretch (size F (ev m)) k ≤ pow (ev m) := by
    rw [pow_ev,show pow m = pow n ⊠ pow t from pow_add _ _,← times_pow,times_comm]
    exact p
  obtain ⟨z,h⟩ := exact_mask (forceOneR (bandR Y m) X m) (ev m)
  refine ⟨z,h.legal (forceOneR (bandR Y m) X m) (forceOneL _ _ _) a,fun r u =>
    (finiteOpen_eq _ _ _).mpr ((h.bans (forceOneL _ _ _) r).mpr ?_)⟩
  exact fun W v => ⟨cell_near (u m) v,cell_near v (u m)⟩

theorem atom_thin (v : Interior X) (Y : Real M) (k : N M) :
    Thin (fun r => Graph (evenTape r) (oddTape r) X Y) k := by
  obtain ⟨t,b,l⟩ := atom_mask v Y k
  exact ⟨_,b,l⟩

def endDigits (s i : N M) := if i < lo (hi s) then look (hi s) i else lo s
def endTape (s : N M) := tape (endDigits s)

theorem endD (v : Num A i) : RV A (fun z => endTape (i z)) := by
  apply FnV.tape
  let i := Num.norm (V.last A)
  exact Num.cond (i.lt v.hi.lo.up) (v.hi.up.look i) v.lo.up

theorem endTape_eq (h : ∀ i, n ≤ i → bit Y i = a) :
    endTape (cp a (Cyl Y n)) = Y := by
  have p (s : N M) : Inside (endDigits s) := by
    let i := Num.norm (V.root M)
    exact graph_exists (Num.cond (i.lt (Num.const _)) ((Num.const _).look i) (Num.const _))
  apply Real.by_bit
  intro i
  rw [endTape,(p _).bit_tape,endDigits,hi_cp,lo_cp,Cyl,lo_tab]
  split
  · rw [look_tab (bitIn _) (by assumption),bit_bool]
  have e := h i ((total _ _).resolve_right (by assumption))
  rw [← e,bit_bool]

theorem represented (h : ¬ NonDyadic Y) : ∃ s, endTape s = Y := by
  obtain ⟨n,p⟩ := Classical.not_forall.mp h
  have z (i : N M) : bit Y i = 0 ∨ bit Y i = 1 := by unfold bit;split <;> simp
  by_cases a : ∃ i, n ≤ i ∧ bit Y i = 0
  · exact ⟨_,endTape_eq (n:=n) (fun i l => (z i).resolve_right (fun q => p ⟨a,i,l,q⟩))⟩
  exact ⟨_,endTape_eq (n:=n) (fun i l => (z i).resolve_left (fun q => a ⟨i,l,q⟩))⟩

def Exceptional (X R : Real M) :=
  ∃ Y, Graph (evenTape R) (oddTape R) X Y ∧ ¬ NonDyadic Y

/-- The covers have numerical names. Taking their least names avoids any
countable choice or determinacy assumption for the exceptional set. -/
theorem dyadic_null (v : Interior X) (k : N M) : Thin (Exceptional X) k := by
  let P := fun i => Shield X (endTape i) (k ⊞ S i)
  have d : SeqDef M P := by
    intro Γ A i j u w
    let a := (Num.const k).add u.s
    apply D.and (boundD (finiteOpenD w) a)
    apply allR
    let r := RV.view (V.last A)
    exact (graphD (evenD r) (oddD r) (RV.const _) (endD u.up)).imp
      (openD (finiteOpenD w.up) a.up r)
  let f := fun i => minim (P i)
  have h : Inside f := graph_exists (minD (P:=fun t => P (asN M t))
    (d (Num.norm (V.root M)).up (Num.norm (V.last _))))
  have g (i) : P i (f i) := (min_spec (P:=P i) (fun z => d (Num.const _) z)
    (atom_mask v _ _)).1
  let T := fun i => finiteOpen (f i)
  let r := fun i => k ⊞ S i
  obtain ⟨B,b⟩ := mark_set (fun _ w => ∃ i, Mark (T i) (r i) w) (by
    apply D.exN
    let n := Num.norm (V.last (base M))
    exact markD (finiteOpenD ((FnV.fixed h).call n)) ((Num.const _).add n.s)
      (Num.norm (V.root M)).hi.up)
  refine ⟨B,(bound_iff _ _).mpr ?_,?_⟩
  · intro m
    have e : SeqDef M (fun i => Hit (T i) (r i) m) := fun a c =>
      hitD (finiteOpenD ((FnV.fixed h).call a)) ((Num.const _).add a.s) (Num.const _) c
    apply geom_cover (hit_count _ _ _) (hit_pred _ _ _) e (fun _ _ z => hit_level z)
      (fun i => (bound_iff _ _).mp (g i).1 m)
    rintro _ ⟨x,rfl,w,l,t,c⟩
    obtain ⟨i,z⟩ := (b _ _).mp t
    exact ⟨i,x,rfl,w,l,z,c⟩
  rintro R ⟨Y,u,l⟩
  obtain ⟨i,rfl⟩ := represented l
  obtain ⟨w,a,c⟩ := (g i).2 R u
  exact ⟨w,(b _ _).mpr ⟨i,a⟩,c⟩

theorem OneLaw.ae (v : OneLaw X U B) (x : Interior X) (k : N M) :
    ∃ E : Real M, Bound E k ∧ ∀ R, ¬ OpenAt E k R → ∀ Y,
      Graph (evenTape R) (oddTape R) X Y → NonDyadic Y ∧
        ∀ j, OpenAt B j R ↔ OpenAt U j Y := by
  obtain ⟨E,w,g⟩ := dyadic_null x k
  refine ⟨E,w,fun R h Y t => ?_⟩
  have l : NonDyadic Y := not_not.mp (fun a => h (g R ⟨Y,t,a⟩))
  refine ⟨l,fun j => (v.exact _ _).trans ⟨fun p => p Y t,?_⟩⟩
  intro a W z
  rwa [unique_image l t z]

theorem TwoLaw.ae (v : TwoLaw X Z U B) (x : Interior X) (z : Interior Z)
    (k : N M) : ∃ E : Real M, Bound E k ∧ ∀ R, ¬ OpenAt E k R → ∀ Y W,
      Graph (evenTape R) (oddTape R) X Y → Graph (evenTape R) (oddTape R) Z W →
        NonDyadic Y ∧ NonDyadic W ∧ ∀ j, OpenAt B j R ↔ OpenAt U j (join Y W) := by
  obtain ⟨E,w,g⟩ := (dyadic_null x (S k)).either (dyadic_null z (S k))
  refine ⟨E,w,fun R h Y W t r => ?_⟩
  have l : NonDyadic Y := not_not.mp (fun a => h (g R (.inl ⟨Y,t,a⟩)))
  have m : NonDyadic W := not_not.mp (fun a => h (g R (.inr ⟨W,r,a⟩)))
  refine ⟨l,m,fun j => (v.exact _ _).trans ⟨fun p => p Y W t r,?_⟩⟩
  intro a V A f s
  rwa [unique_image l t f,unique_image m r s]

end FirstJump.Scalar.Internal
