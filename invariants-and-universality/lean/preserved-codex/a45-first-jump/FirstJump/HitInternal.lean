import FirstJump.AttainmentInternal
import FirstJump.MassInternal
import FirstJump.PackedInternal
import RR.ModelPairSplit
import FirstJump.BoundInternal

/-!
The positive observation lower bound in the model.  All prefix lengths,
table codes and finite counts belong to the model, including for models
whose natural numbers are externally nonstandard.
-/
open IU16410 IU823FO IU821FO IU8111 IU8114 RR.Internal RR.Internal.Reading
open FirstJump.PackedInternal FirstJump.SimulationInternal FirstJump.MassInternal
noncomputable section
namespace FirstJump.HitInternal
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 2800000
set_option maxRecDepth 5000
variable {Γ : Type u} {A : Ctx M Γ} {w i : Γ → N M} {x : Γ → Real M}
variable {T : Real M → Real M} {k l j n m q : N M} {r u U W : Real M}

/-- Pointwise matching suffices, and permits blank outputs. -/
def Matches (T : Real M → Real M) (q : N M) :=
  ∀ r, lo (read q r) = 1 → hi (read q r) = Cyl (T r) (lo q)

/-- The candidate prefix is constant over the entire input cell. -/
def Constant (T : Real M → Real M) (k w : N M) :=
  ∀ r, InCyl r w → Agree (T (sample w)) (T r) k

def row (T : Real M → Real M) (k w : N M) :=
  if Constant T k w then cp 1 (Cyl (T (sample w)) k) else 0

theorem constantD (d : MapD T) (k : N M) (v : Num A w) :
    D A (fun t => Constant T k (w t)) := by
  apply allR
  let a := RV.view (V.last A)
  exact (inCylD a v.up).imp (agreeD (d (sampleD v.up)) (d a) (Num.const _))

theorem row_inside (d : MapD T) (k : N M) : Inside (row T k) := by
  let v := Num.norm (V.root M)
  exact graph_exists (Num.cond (constantD d k v)
    ((Num.const 1).cp (cylD (d (sampleD v)) (Num.const k))) (Num.const 0))

/-- The lookup key is the actual model word code.  All such keys lie
strictly below the internal table length. -/
def table (T : Real M → Real M) (k l : N M) :=
  PackedInternal.code k l (tab (S (lastWord l)) (row T k))

theorem read_table (d : MapD T) (k l : N M) (r : Real M) :
    read (table T k l) r = row T k (Cyl r l) := by
  rw [table, read_code, look_tab (row_inside d k) (ltS.mpr (level_le l _ ⟨r,rfl⟩))]

theorem table_matches (d : MapD T) (k l : N M) : Matches T (table T k l) := by
  intro r
  rw [read_table d, table, PackedInternal.code, lo_cp, row]
  split
  · rename_i h
    rw [hi_cp]
    exact fun _ => cyl_eq (h r (own _ _))
  rw [lo_zero]
  exact fun h => (nz h.symm).elim

theorem selected_iff (h : Matches T q) (r u : Real M) :
    selected q r u ↔ lo (read q r) = 1 ∧ Agree (T r) u (lo q) := by
  apply and_congr_right
  intro e
  rw [h r e, ← cyl_eq (agreeCyl (sample_mem (Cyl (T r) (lo q))))]
  exact ⟨agreeCyl,fun a => (own _ _).transfer (by rw [Cyl,lo_tab]; exact a)⟩

/-- Continuity only at the coefficient tapes needed in the good set. -/
def ContinuousAt (T : Real M → Real M) (r : Real M) :=
  ∀ k, ∃ l, ∀ s, Agree r s l → Agree (T r) (T s) k

theorem eventually_nonblank (d : MapD T) (h : ContinuousAt T r) (k : N M) :
    ∃ a, ∀ l, a ≤ l → lo (read (table T k l) r) = 1 := by
  obtain ⟨a,g⟩ := h k
  refine ⟨a,fun l b => ?_⟩
  have p : Constant T k (Cyl r l) := by
    intro y v i t
    exact (g _ ((agreeCyl (sample_mem _)).mono b) i t).symm.trans
      (g _ ((agreeCyl v).mono b) i t)
  rw [read_table d, row, ite_eq_left p, lo_cp]

/-- The coefficient tape inside the pair X = (r ⊕ t) ⊕ s. -/
def rho (X : Real M) := tape (fun i => bit X (ev (ev i)))

theorem rhoD : MapD (rho (M:=M)) := by
  intro Γ A x h
  apply FnV.tape
  let z := Num.norm (V.last A)
  exact bitD h.up ((z.add z).add (z.add z))

theorem rho_bit (X : Real M) (i : N M) : bit (rho X) i = bit X (ev (ev i)) := by
  let z := Num.norm (V.root M)
  have c : Inside (fun i => bit X (ev (ev i))) :=
    graph_exists (bitD (RV.const _) ((z.add z).add (z.add z)))
  exact (c.bit_tape i).trans (bit_bool _ _)

theorem rho_join (r t s : Real M) : rho (join (join r t) s) = r := by
  apply Real.by_bit
  intro j
  exact (rho_bit _ j).trans (((join_spec (join r t) s (ev j)).1).trans (join_spec r t j).1)

theorem rho_agree {a b : Real M} (h : Agree a b (ev (ev n))) :
    Agree (rho a) (rho b) n := by
  intro j l
  rw [rho_bit,rho_bit]
  exact h _ (trans (next _) (evlt (trans (next _) (evlt l))))

theorem continuous_composed {a : Real M} (h : ContinuousAt T (rho a)) :
    ContinuousAt (fun x => T (rho x)) a := by
  intro j
  obtain ⟨l,y⟩ := h j
  exact ⟨ev (ev l),fun _ e => y _ (rho_agree e)⟩

/-- Local uniformity on the closed core suffices to obtain a single
internal stage.  The conclusion holds on the entire surviving clopen set. -/
theorem uniform {P : N M → Real M → Prop}
    (d : ChoiceDef M P)
    (up : ∀ m n, m ≤ n → ∀ x, P m x → P n x)
    (cover : ∀ x, ¬OpenAt U 0 x → ∃ n, ∀ y, Agree x y n → P n y) :
    ∃ n, ∀ x, leftIn U n x → P n x := by
  let Q := fun n x => stage U 0 n x ∨ ∀ y, Agree x y n → P n y
  have f : ChoiceDef M Q := by
    intro Γ A i x n a
    apply D.or (stageD (RV.const _) (Num.const _) n a)
    apply allR
    let y := RV.view (V.last A)
    exact (agreeD a.up y n.up).imp (d n.up y)
  have g (n) : Local n (Q n) := by
    intro x y h v
    exact v.imp (stageL _ _ _ _ _ h)
      (fun a z e => a z (fun i l => (h i l).trans (e i l)))
  have j (m n) (l : m ≤ n) (x) (s : Q m x) : Q n x :=
    s.imp (stage_mono l _) (fun t y e => up _ _ l _ (t y (e.mono l)))
  have b (x) : ∃ n, Q n x := by
    by_cases h : OpenAt U 0 x
    · obtain ⟨n,e⟩ := (covered _ _ _).mp h
      exact ⟨n,.inl e⟩
    obtain ⟨n,e⟩ := cover x h
    exact ⟨n,.inr e⟩
  obtain ⟨n,a⟩ := bounded_stage f g j b
  exact ⟨n,fun x h => (a x).resolve_left h x (fun _ _ => rfl)⟩

theorem matching_on_core (d : MapD T)
    (ct : ∀ x, ¬OpenAt U 0 x → ContinuousAt T (rho x)) (k : N M) :
    ∃ q, lo q = k ∧ Matches T q ∧ ∀ x, ¬OpenAt U 0 x → lo (read q (rho x)) = 1 := by
  let P := fun l x => Constant T k (Cyl (rho x) l)
  have h : ChoiceDef M P := fun i a => constantD d k (cylD (rhoD a) i)
  have up (m n) (e : m ≤ n) (x) (p : P m x) : P n x := by
    have q (y) (v : InCyl y (Cyl (rho x) n)) : InCyl y (Cyl (rho x) m) :=
      (own _ _).transfer (by rw [Cyl,lo_tab]; exact (agreeCyl v).mono e)
    intro y v i l
    exact (p _ (q _ (sample_mem _)) i l).symm.trans (p _ (q _ v) i l)
  have cover (x) (v : ¬OpenAt U 0 x) : ∃ n, ∀ y, Agree x y n → P n y := by
    obtain ⟨a,g⟩ := ct x v k
    refine ⟨ev (ev a),fun y u => ?_⟩
    have r (s) (e : InCyl s (Cyl (rho y) (ev (ev a)))) : Agree (rho x) s a :=
      fun i l => (rho_agree u i l).trans
        ((agreeCyl e).mono (ll (leP _ _) (leP _ _)) i l)
    exact fun s e i l =>
      (g _ (r _ (sample_mem _)) i l).symm.trans (g _ (r _ e) i l)
  obtain ⟨l,p⟩ := uniform h up cover
  refine ⟨table T k l,by rw [table,PackedInternal.code,lo_cp],table_matches d _ _,?_⟩
  intro x hx
  have z := p x (fun t => hx (stage_open _ t))
  rw [read_table d,row,ite_eq_left z,lo_cp]

open RR.Internal.Listing.Lottery.Shift.Energy (join_agree)

/-- Pick the output length before looking for any matching selector.
Membership includes every continuation of the chosen prefix. -/
theorem prefix_in_open (d : MapD T)
    (ct : ∀ x, ¬OpenAt U 0 x → ContinuousAt T (rho x))
    (inside : ∀ x, ¬OpenAt U 0 x → OpenAt W j (join x (T (rho x)))) :
    ∃ k, ∀ x, ¬OpenAt U 0 x → ∀ u, Agree (T (rho x)) u k → OpenAt W j (join x u) := by
  let P := fun k x => ∀ u, Agree (T (rho x)) u k → OpenAt W j (join x u)
  have h : ChoiceDef M P := by
    intro Γ A i x n a
    apply allR
    let u := RV.view (V.last A)
    exact (agreeD (d (rhoD a.up)) u n.up).imp (openR _ _ (a.up.join u))
  have up (m n) (e : m ≤ n) (x) (p : P m x) : P n x :=
    fun u g => p _ (g.mono e)
  have cover (x) (v : ¬OpenAt U 0 x) : ∃ k, ∀ y, Agree x y k → P k y := by
    obtain ⟨n,g⟩ := (covered _ _ _).mp (inside x v)
    obtain ⟨l,p⟩ := continuous_composed (ct x v) n
    refine ⟨plus l n,fun y a u e => stage_open _ (stageL _ _ _ _ _ ?_ g)⟩
    have b : Agree (T (rho x)) u n := fun i h =>
      (p y (a.mono (leP _ _)) i h).trans (e i (tll h (leQ _ _)))
    exact (join_agree (a.mono (leQ _ _)) b).mono (leP _ _)
  obtain ⟨k,v⟩ := uniform h up cover
  exact ⟨k,fun x h => v x (fun t => h (stage_open _ t))⟩

/-- Compactness in the last coordinate gives a common horizon for every
extension of one fixed output cell. -/
theorem all_extensions {X z : Real M}
    (g : ∀ u, Agree z u k → OpenAt W j (join X u)) :
    ∃ n, k ≤ n ∧ ∀ u, Agree z u k → stage W j n (join X u) := by
  let Q := fun n u => k ≤ n ∧ (Agree z u k → stage W j n (join X u))
  have d : ChoiceDef M Q := fun n u => ((Num.const _).le n).and
    ((agreeD (RV.const _) u (Num.const _)).imp
      (stageD (RV.const _) (Num.const _) n ((RV.const _).join u)))
  have l (n) : Local n (Q n) := by
    rintro a b e ⟨v,t⟩
    refine ⟨v,fun h => stageL _ _ _ _ _ ?_ (t ?_)⟩
    · exact (join_agree (fun _ _ => rfl) e).mono (leP _ _)
    exact fun i u => (h i u).trans (e i (tll u v)).symm
  have up (m n) (p : m ≤ n) (u) (h : Q m u) : Q n u :=
    ⟨ll h.1 p,fun b => stage_mono p _ (h.2 b)⟩
  have all (u) : ∃ n, Q n u := by
    by_cases e : Agree z u k
    · obtain ⟨n,t⟩ := (covered _ _ _).mp (g u e)
      exact ⟨plus k n,leP _ _,fun _ => stage_mono (leQ _ _) _ t⟩
    exact ⟨k,refl _,fun h => (e h).elim⟩
  obtain ⟨n,h⟩ := bounded_stage d l up all
  exact ⟨n,(h z).1,fun u => (h u).2⟩

/-- The horizon works for all surviving pairs, so cardinal comparisons
can be made at one internal finite level. -/
theorem finite_observation (d : MapD T)
    (ct : ∀ x, ¬OpenAt U 0 x → ContinuousAt T (rho x))
    (inside : ∀ x, ¬OpenAt U 0 x → ∀ u, Agree (T (rho x)) u k → OpenAt W j (join x u)) :
    ∃ n, ∀ x, leftIn U n x → ∀ u, Agree (T (rho x)) u k → stage W j n (join x u) := by
  let P := fun n x => ∀ u, Agree (T (rho x)) u k → stage W j n (join x u)
  have h : ChoiceDef M P := by
    intro Γ A i x n a
    apply allR
    let u := RV.view (V.last A)
    exact (agreeD (d (rhoD a.up)) u (Num.const _)).imp
      (stageD (RV.const _) (Num.const _) n.up (a.up.join u))
  have up (m n) (e : m ≤ n) (x) (p : P m x) : P n x :=
    fun u g => stage_mono e _ (p u g)
  apply uniform h up
  intro x v
  obtain ⟨n,_,t⟩ := all_extensions (inside x v)
  obtain ⟨l,p⟩ := continuous_composed (ct x v) k
  refine ⟨plus l n, fun y a u e => stage_mono (leQ _ _) _ ?_⟩
  have b : Agree (T (rho x)) u k :=
    fun i w => (p y (a.mono (leP _ _)) i w).trans (e i w)
  exact stageL _ _ _ _ _ ((join_agree (a.mono (leQ _ _)) (fun _ _ => rfl)).mono
    (leP _ _)) (t _ b)


open RR.Internal.Listing.Lottery RR.Internal.Listing.Lottery.Shift.Energy
open RR.Internal.Listing.Lottery.Shift (coins_at)
open FirstJump.BoundInternal (block_size fiberR split_exists scaled_sigma stretched fsIn)

/-- A lower bound obtained by counting each surviving first-coordinate
row and one complete last-coordinate cylinder inside that row. -/
theorem rows_lower {P A : Real M → Prop}
    (p : Region M P) (l : Local (ev n) P) (a : Region M A) (t : Local n A)
    (v : k ≤ n)
    (h : ∀ x, A x → ∃ z, ∀ y, Agree z y k → P (join x y)) :
    stretch (size A n) n ≤ stretch (size P (ev n)) k := by
  obtain ⟨c,z⟩ := coins_at n
  have u := c.full
  rw [z] at u
  have g := look_in c.list
  have a0 := measured_in c (indM a)
  have a1 : sigma (pow n) (fun i => ind A (point c i)) = size A n :=
    (ind_mass c a (by rwa [z])).trans (by rw [z])
  rw [BoundInternal.split_sum p l g u,← scaled_sigma (fsIn p n g),← a1,← scaled_sigma a0]
  apply sigma_mono (stretched a0 _) (stretched (fsIn p n g) _)
  intro i _
  let x := point c i
  by_cases b : A x
  · obtain ⟨y,e⟩ := h x b
    rw [show ind A (point c i) = 1 from ite_eq_left b]
    change pow n ≤ _
    rw (occs := .pos [1]) [← block_size y v]
    apply stretch_mono
    exact size_mono (blockR (univR M) _ _) (fiberR p x) n (fun u w => e u w.1)
  rw [show ind A (point c i) = 0 from ite_eq_right b,zero_stretch]
  exact zle _

/-- All finite clopen approximants of the closed core have surviving
mass strictly above 1 − 2⁻ᵇ, after multiplying by 2ᵃ. The normalization
exponent is the sum of the two input cylinder lengths. -/
def Dense (U : Real M) (b a : N M) :=
  ∀ n, a ≤ n → ¬Ratio true b (stretch (size (leftIn U n) n) a) (pow n)

variable {a b p c : N M}

theorem dense_of_cut {x : Real M} (h : ¬Cut true U b x a) : Dense U b a := by
  intro n l e
  apply h
  refine ⟨n,zle _,l,?_⟩
  change plus (stretch (amt (leftIn U n) x a n) b) (amt universeSet x a n)
    ≤ stretch (amt universeSet x a n) b
  apply cancel_stretch (n:=a)
  rw [stretch_add,stretch_swap _ b,stretch_swap (amt universeSet x a n) b,block_size x l]
  have t : amt (leftIn U n) x a n ≤ size (leftIn U n) n :=
    size_mono (blockR (leftR U n) _ _) (leftR U n) n (fun _ z => z.2)
  exact ll (monoL _ (stretch_mono _ (stretch_mono _ t))) e

theorem dense_bound (d : Dense U b a) (h : pow b = S m) (l : a ≤ n) :
    stretch m n < stretch (size (leftIn U n) n) (plus a b) := by
  rw [stretch_assoc]
  apply (total _ _).resolve_left
  intro e
  apply d n l
  change plus (stretch (stretch (size (leftIn U n) n) a) b) (pow n) ≤ stretch (pow n) b
  rw [scaled_pow,h,show S m = plus m 1 by rw [show (1 : N M) = S 0 from rfl,ps,p0],
    stretch_add]
  exact monoL _ e


local instance : Std.Associative (@plus M) := ⟨add_assoc⟩
local instance : Std.Commutative (@plus M) := ⟨comm⟩

/-- The exact internal mass comparison at the requested index. The
witness is an actual stage of the packed open set. -/
theorem above_of_core (d : MapD T)
    (ct : ∀ x, ¬OpenAt U 0 x → ContinuousAt T (rho x))
    (density : Dense U b (plus (lo p) (lo c))) (threshold : pow b = S m)
    (inside : ∀ x, ¬OpenAt U 0 x → ∀ u, Agree (T (rho x)) u (lo q) →
      OpenAt W (cp j q) (join x u)) :
    MassInternal.Above W (exponent p c) (cp j q) m b := by
  obtain ⟨t,h⟩ := finite_observation d ct inside
  let a := plus (lo p) (lo c)
  let n := plus (plus t (lo q)) a
  have tn : t ≤ n := ll (leP _ _) (leP _ _)
  have kn : lo q ≤ n := ll (leQ _ _) (leP _ _)
  have an : a ≤ n := leQ _ _
  have z : stretch (size (leftIn U n) n) n ≤ stretch (charge W (cp j q) (ev n)) (lo q) := by
    apply rows_lower (stageR _ _ _) (stageL _ _ _) (Reading.leftR _ _) (Reading.leftL _ _) kn
    intro x hx
    exact ⟨T (rho x),fun y v => stage_mono (ll tn (leP _ _)) _
      (h x (fun e => hx (stage_mono tn _ e)) y v)⟩
  have lower := stretch_lt n (dense_bound density threshold an)
  rw [stretch_swap _ (plus a b)] at lower
  have full := tll lower (stretch_mono _ z)
  refine ⟨ev n,?_⟩
  rw [ev,stretch_assoc m,PackedInternal.exponent,hi_cp]
  rw [← stretch_assoc (charge _ _ _)] at full
  rw [show plus b (plus (plus (lo q) (lo p)) (lo c)) = plus (lo q) (plus a b) by
    dsimp only [a]; ac_rfl]
  exact full

variable {f : Real M} {e : N M}

/-- On the closed core the unmodified computation succeeds with the
true transform tape. There are no assumptions about any selector. -/
def Good (T : Real M → Real M) (U f : Real M) (e a p c j : N M) :=
  ∀ r t s, ¬OpenAt U 0 (join (join r t) s) →
    InCyl (join r t) p ∧ InCyl s c ∧ ContinuousAt T r ∧
      nested f e a j (join (join (join r t) s) (T r))

theorem good_continuous (g : Good T U f e a p c j) :
    ∀ x, ¬OpenAt U 0 x → ContinuousAt T (rho x) := by
  intro x hx
  obtain ⟨y,s,rfl⟩ := split_exists x
  obtain ⟨r,t,rfl⟩ := split_exists y
  rw [rho_join]
  exact (g _ _ _ hx).2.2.1

/-- Obtain a single uniform length and a matching nonblank selection
on every core point, then pay for the entire selected output cylinder. -/
theorem exists_matching_above (d : MapD T)
    (g : Good T U f e a p c j)
    (density : Dense U b (plus (lo p) (lo c))) (threshold : pow b = S m)
    (eq : ∀ q r t s u, OpenAt W (cp j q) (join (join (join r t) s) u) ↔
      packed f e a p c j q r t s u) :
    ∃ q, Matches T q ∧ MassInternal.Above W (exponent p c) (cp j q) m b := by
  obtain ⟨_,V,_,_,v⟩ := nested_test f e a
  have ct := good_continuous g
  have inside : ∀ x, ¬OpenAt U 0 x → OpenAt V j (join x (T (rho x))) := by
    intro x hx
    obtain ⟨y,s,rfl⟩ := split_exists x
    obtain ⟨r,t,rfl⟩ := split_exists y
    rw [rho_join,v]
    exact (g _ _ _ hx).2.2.2
  obtain ⟨k,h⟩ := prefix_in_open d ct inside
  obtain ⟨q,qk,matchq,nb⟩ := matching_on_core d ct k
  refine ⟨q,matchq,above_of_core d ct density threshold ?_⟩
  intro x hx u hu
  obtain ⟨y,s,rfl⟩ := split_exists x
  obtain ⟨r,t,rfl⟩ := split_exists y
  obtain ⟨hp,hc,_⟩ := g _ _ _ hx
  apply (eq q r t s u).mpr
  refine ⟨hp,hc,(selected_iff matchq _ _).mpr ?_,(v j _).mp (h _ hx _ (qk ▸ hu))⟩
  have bn := nb _ hx
  rw [rho_join] at bn hu
  exact ⟨bn,hu⟩


theorem continuousD (d : MapD T) (v : RV A x) :
    D A (fun t => ContinuousAt T (x t)) := by
  apply D.allN
  apply D.exN
  apply allR
  let k := (Num.norm (V.last A)).up.up
  let l := (Num.norm (V.last A.up)).up
  let y := RV.view (V.last A.up.up)
  exact (agreeD v.up.up.up y l).imp (agreeD (d v.up.up.up) (d y) k)

/-- Success on the true transform graph is an internal predicate. -/
theorem successR (d : MapD T) (f : Real M) (e a j : N M) :
    Region M (fun x => ContinuousAt T (rho x) ∧ nested f e a j (join x (T (rho x)))) := by
  obtain ⟨_,V,_,_,v⟩ := nested_test f e a
  simp only [← v]
  exact fun h => (continuousD d (rhoD h)).and (openR V j (h.join (d (rhoD h))))

theorem success_of_programs {r t s y V : Real M} {g : Fn M} (ct : ContinuousAt T r)
    (i : Finite.Implements (join f (join r t)) e (bit y))
    (h : Finite.Implements (join y s) a g) (v : Enumerates g V) (u : OpenAt V j (T r)) :
    ContinuousAt T (rho (join (join r t) s)) ∧
      nested f e a j (join (join (join r t) s) (T (rho (join (join r t) s)))) := by
  rw [rho_join]
  exact ⟨ct,(nested_exact i h v _).mpr u⟩

/-- One enumerator for all observation levels and all selectors.
The matching selector may depend on the level and the core.
For example, at b = 4 the strict threshold is 15/16. -/
theorem packed_hit (f : Real M) (e a p c : N M) :
    ∃ h W, Computes (bit f) h ∧ Enumerates h W ∧
      (∀ j q r t s u, OpenAt W (cp j q) (join (join (join r t) s) u) ↔
        packed f e a p c j q r t s u) ∧
      ∀ (T : Real M → Real M) U j b m, MapD T → Good T U f e a p c j →
        Dense U b (plus (lo p) (lo c)) → pow b = S m →
        ∃ q, Matches T q ∧ MassInternal.Above W (exponent p c) (cp j q) m b := by
  obtain ⟨h,W,co,en,eq⟩ := packed_test f e a p c
  exact ⟨h,W,co,en,eq,fun _ _ j _ _ d g s b => exists_matching_above d g s b (eq j)⟩

end FirstJump.HitInternal
