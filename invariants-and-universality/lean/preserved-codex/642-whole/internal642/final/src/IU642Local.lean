import IU642Restriction
import IU642Transport

open InvariantsUniversality.Chapter6
open IU16410
noncomputable section
namespace IU823FO.CM642
universe u v
variable {I : Model.{u}} {M : Model.{v}}
open Classical
set_option maxHeartbeats 1500000
set_option maxRecDepth 4000

/-- Finite data of the inner compact reduction and the compressed tree.
The image must be contained in the image of that particular lifted tree. -/
def CompactData (r : Real M) (a p m t : Fn M) :=
  Tree a p ∧ Tree m t ∧ Reduces p ∧ Reduces t ∧
    (∀ x, Gdelta r (tableMap p x)) ∧
    (∀ x, ∃ y, Decodes r (tableMap p y) (tableMap t x)) ∧
    ∀ n x y, Accuracy m n x y (tableMap t x) (tableMap t y)

namespace Layer
variable (e : Layer I M)

theorem tree_iff {m t : Fn I} (dm : Inside m) (dt : Inside t) :
    Tree (e.fn m) (e.fn t) ↔ Tree m t := by
  refine ⟨fun h => ⟨dm,dt,?_,?_,?_⟩,e.tree_up⟩
  · have u := h.2.2.1
    rwa [← e.zero,e.call dm,e.eq] at u
  · intro n
    have u := h.2.2.2.1 (e.nn n)
    rwa [← e.succ,e.call dm,e.call dm,e.lt] at u
  intro a n
  have u := h.2.2.2.2 (e.real a) (e.nn n)
  rwa [e.init,e.call dt,← e.low,e.call dm,e.eq,e.table dt,e.fit] at u

theorem compact_down {r : Real I} {s : Fn M} (ds : Inside s)
    (c : Codes s (e.real r)) (good : Sound (e.real r))
    {p t : Fn I} (dp : Inside p) (dt : Inside t)
    (meet : ∀ x, Gdelta r (tableMap p x))
    (hit : ∀ x, ∃ y, Decodes (e.real r) (tableMap (e.fn p) y) (tableMap (e.fn t) x))
    (dom : ∀ x, Gdelta (e.real r) (tableMap (e.fn p) x)) :
    ∀ x, ∃ y, Decodes r (tableMap p y) (tableMap t x) := by
  obtain ⟨_,_,val,cont,_⟩ := e.recover ds c good
  let f := fun y => fromCode r (tableMap p y)
  have df : MapCode f := fun u => read_local r (table_local dp u)
  have cf : Continuous f := by
    intro a n
    obtain ⟨l,h⟩ := cont _ (meet a) n
    obtain ⟨k,u⟩ := table_cont dp a l
    exact ⟨k,fun b e' => h _ (meet b) (u _ e')⟩
  have hf : ∀ x, ∃ y, f y = tableMap t x := by
    apply (compact_test df cf (table_cont dt)).mpr
    intro w n
    obtain ⟨y,d⟩ := hit (e.real (padded w))
    rw [e.table dt] at d
    have u := (c.domain _).mp (dom y)
    have h := (c.exact ds u _).mp d
    obtain ⟨l,k⟩ := continuous_on ds u (e.nn n)
    obtain ⟨j,b⟩ := table_cont (e.internal p) y l
    obtain ⟨v,q⟩ := e.onto (initial y j)
    have bv := k _ (b _ (sample y j))
    rw [q,e.pad,e.table dp,← e.compatible ds c (meet (padded v)),h,e.agreement] at bv
    exact ⟨v,bv⟩
  intro x
  obtain ⟨y,h⟩ := hf x
  rw [← h]
  exact ⟨y,val _ (meet _)⟩

/-- Absoluteness for the actual fixed pair of trees, in both directions.
Only the real parameter and the four natural-number tables are shared. -/
theorem compact_iff {r : Real I} {s : Fn M} (ds : Inside s)
    (c : Codes s (e.real r)) (good : Sound (e.real r))
    {a p m t : Fn I} (da : Inside a) (dp : Inside p) (dm : Inside m) (dt : Inside t) :
    CompactData (e.real r) (e.fn a) (e.fn p) (e.fn m) (e.fn t) ↔ CompactData r a p m t := by
  unfold CompactData
  rw [e.tree_iff da dp,e.tree_iff dm dt,e.reduction dp,e.reduction dt]
  constructor
  · rintro ⟨u,v,rp,rt,dom,hit,acc⟩
    have d (x) : Gdelta r (tableMap p x) := by
      have b := dom (e.real x)
      rwa [e.table dp,e.open_set] at b
    refine ⟨u,v,rp,rt,d,e.compact_down ds c good dp dt d hit dom,?_⟩
    intro n x y
    have h := acc (e.nn n) (e.real x) (e.real y)
    rwa [e.table dt,e.table dt,e.accurate dm] at h
  rintro ⟨u,v,rp,rt,d,h,b⟩
  obtain ⟨k,l,z⟩ := e.compact_up ds c u v d h b
  refine ⟨u,v,rp,rt,fun x => (c.domain _).mpr (k x),?_,z⟩
  intro x
  obtain ⟨y,w⟩ := l x
  exact ⟨y,(c.exact ds (k y) _).mpr w⟩

end Layer

def masked (a b : CM202.C) (l : ℕ) : CM202.C := fun i => if i < l then b i else a i

theorem masked_band (a b : CM202.C) {l r : ℕ} (h : l ≤ r) :
    CM202.band (masked a b l) b 0 r = CM202.band a b l r := by
  have z : CM202.band (masked a b l) b 0 l = 0 := by
    rw [CM202.band_zero]
    apply Finset.sum_eq_zero
    intro i hi
    simp [CM202.toll,masked,Finset.mem_range.mp hi]
  rw [← CM202.band_split _ _ h,z,zero_add]
  apply Finset.sum_congr rfl
  intro i hi
  simp [CM202.toll,masked,not_lt.mpr (Finset.mem_Ico.mp hi).1]

theorem std_band (a b : Real M) (l r : ℕ) :
    band a b (std M l) (std M r) =
      std M (nativeSum (masked (ordinary a) (ordinary b) l) (ordinary b) r) := by
  induction r with
  | zero => exact iter_zero _ (bandStep a b _)
  | succ n ih =>
    have q : (if std M n < std M l then 0 else delta a b (std M n)) =
        std M (if masked (ordinary a) (ordinary b) l n = ordinary b n then 0 else n.factorial) := by
      by_cases p : n < l
      · rw [ite_eq_left (std_lt.mpr p),masked,ite_eq_left p,ite_eq_left rfl]; rfl
      rw [ite_eq_right (mt std_lt.mp p),masked,ite_eq_right p,delta]
      by_cases k : ordinary a n = ordinary b n
      · rw [ite_eq_left k,ite_eq_left ((bit_eq a b n).mpr k)]; rfl
      rw [ite_eq_right k,ite_eq_right (mt (bit_eq a b n).mp k),std_fac]
    unfold band at *
    rw [show std M (n+1) = S (std M n) from rfl,iter_succ _ (bandStep a b _),ih,q,
      nativeSum,← std_plus,← std_mul]
    rfl

theorem std_two (M : Model.{v}) (n : ℕ) :
    pow2 (std M n) = std M (2^n) := by
  have u : Step (M:=M) (fun _ z => plus z z) := fun _ h => h.add h
  induction n with
  | zero => rw [pow_zero]; exact iter_zero _ u
  | succ n ih =>
    unfold pow2 at *
    rw [show std M (n+1) = S (std M n) from rfl,iter_succ _ u,ih,std_plus,pow_succ,Nat.mul_two]

theorem accuracy_scale (v t f k d : ℝ) (hf : 0 < f) (hk : 0 < k) (hd : 0 < d) :
    (v * k * d < t * f * d + f * k ∧ t * f * d < v * k * d + f * k) ↔
      |v / f - t / k| < 1 / d := by
  rw [abs_lt]
  constructor
  · rintro ⟨a,b⟩
    constructor <;> field_simp <;> linarith
  · rintro ⟨a,b⟩
    field_simp at a b
    constructor <;> linarith

/-- Between ordinary endpoints the integer comparison is precisely the
printed strict block estimate, with zero-based bits and one-based weights. -/
theorem accuracy_exact {m : Fn M} (n l r : ℕ) (h : l ≤ r)
    (hl : m (std M n) = std M l) (hr : m (std M (n+1)) = std M r)
    (x y a b : Real M) :
    Accuracy m (std M n) x y a b ↔
      |CM202.band (ordinary a) (ordinary b) l r - CM202.toll (ordinary x) (ordinary y) n| <
        CM202.err n := by
  let t : ℕ := if ordinary x n = ordinary y n then 0 else 1
  let v := nativeSum (masked (ordinary a) (ordinary b) l) (ordinary b) r
  have eq : (if bit x (std M n) = bit y (std M n) then 0 else
      mul (fac (std M r)) (pow2 (std M (n+2)))) =
      std M (t * r.factorial * 2^(n+2)) := by
    by_cases u : ordinary x n = ordinary y n
    · rw [ite_eq_left ((bit_eq _ _ _).mpr u)]
      simp [t,u,std]
    rw [ite_eq_right (mt (bit_eq _ _ _).mp u),std_fac,std_two,std_mul]
    simp [t,u]
  have w : CM202.toll (ordinary x) (ordinary y) n = (t : ℝ) / ((n : ℝ) + 1) := by
    by_cases u : ordinary x n = ordinary y n <;> simp [t,CM202.toll,CM202.wt,u]
  have bnd : CM202.band (ordinary a) (ordinary b) l r = (v : ℝ) / (r.factorial : ℝ) := by
    have u : 0 < (r.factorial : ℝ) := by positivity
    dsimp [v]
    rw [native_exact,masked_band _ _ h,mul_comm,mul_div_cancel_right₀ _ u.ne']
  have z : CM202.err n = 1 / (2:ℝ)^(n+2) := by rw [CM202.err,div_pow,one_pow]
  have step : S (std M n) = std M (n+1) := rfl
  have two : S (std M (n+1)) = std M (n+2) := rfl
  unfold Accuracy
  dsimp only
  rw [step,hr,hl,two,eq,std_band,std_two,std_fac,std_mul,std_mul,std_mul,
    std_plus,std_plus,std_lt,std_lt,w,bnd,z,
    ← accuracy_scale _ _ _ _ _ (by positivity) (by positivity) (by positivity)]
  dsimp [v]
  norm_cast


/-- Existence of the two internal sets uses only the local parameter, without
reference to the strategy, the payoff or the bijection in the outer model. -/
theorem decoded_sets (r : Real M) :
    ∃ D₀ F, (∀ z, M.mem z D₀ ↔ ∃ x : Real M, z = x.v ∧ Gdelta r x) ∧
      (∀ z, M.mem z F ↔ ∃ x : Real M, Gdelta r x ∧ z = M.ordered x.v (fromCode r x).v) := by
  have d : D (base M) (fun z => ∃ a : Real M, z = a.v ∧ Gdelta r a) := by
    apply D.exR; apply D.and
    · fr
    have v := RV.view (V.last (base M))
    unfold Gdelta TestAt
    apply D.allN; apply D.exN; apply D.and
    · fd
    exact dfits v.up.up (Num.norm (V.last _))
  obtain ⟨D₀,u⟩ := sep (M.power M.omega) d
  have hD (z) : M.mem z D₀ ↔ ∃ a : Real M, z = a.v ∧ Gdelta r a := by
    rw [u]
    refine ⟨And.right,fun h => ⟨?_,h⟩⟩
    obtain ⟨a,rfl,_⟩ := h
    exact (M.power_spec _ _).mpr a.sub
  have f : V (base M) (fun z => M.ordered z (fromCode r (view M z)).v) :=
    (V.root _).ord (read_local r (RV.view (V.root _))).v
  obtain ⟨F,hF⟩ := IU823FO.replace D₀ f
  refine ⟨D₀,F,hD,fun z => ?_⟩
  rw [hF]
  constructor
  · rintro ⟨w,hw,rfl⟩
    obtain ⟨a,rfl,ha⟩ := (hD w).mp hw
    exact ⟨a,ha,by rw [view_eq]⟩
  · rintro ⟨a,ha,rfl⟩
    exact ⟨a.v,(hD _).mpr ⟨a,rfl,ha⟩,by rw [view_eq]⟩

/-- The real-code interpretation required of a local layer. -/
def LocalLift (r : Real M) :=
  (∃ D₀ F, (∀ z, M.mem z D₀ ↔ ∃ x : Real M, z = x.v ∧ Gdelta r x) ∧
      (∀ z, M.mem z F ↔ ∃ x : Real M, Gdelta r x ∧ z = M.ordered x.v (fromCode r x).v)) ∧
  (∀ j a, TestAt r j a → ∃ l, ∀ b, Agree a b l → TestAt r j b) ∧
  (∀ v, ∃ a, Fits a v ∧ Gdelta r a) ∧
  (∀ a, Gdelta r a → ∀ b, Decodes r a b ↔ fromCode r a = b) ∧
  (∀ a, Gdelta r a → ∀ n, ∃ l, ∀ b, Gdelta r b → Agree a b l →
    Agree (fromCode r a) (fromCode r b) n) ∧
  (∀ a b, Gdelta r a → Gdelta r b → (Harm a b ↔ Harm (fromCode r a) (fromCode r b))) ∧
  ∀ (rev : Bool) (K : N M), ∃ R, Ranked (Failure r rev K) R

/-- One code works simultaneously for every membership layer containing
it. The last two clauses are about fixed tables, not existence of trees. -/
theorem localized_lift (ad : AD M) {B : M.obj} (h : Full M B) :
    ∃ (J : M.obj) (s : Fn M) (r : Real M),
      Bijection M B J ∧ Strategy J s ∧ Codes s r ∧ Sound r ∧
      (∀ x, Gdelta r x → Rel J x (lift s x) ∧ M.mem (cls (lift s x)) B) ∧
      ∀ (I : Model.{u}) (e : Layer I M) (p : Real I), e.real p = r →
        LocalLift p ∧
        (∀ x, Gdelta p x → e.real (fromCode p x) = lift s (e.real x)) ∧
        (∀ a f m t, Inside a → Inside f → Inside m → Inside t →
          (CompactData r (e.fn a) (e.fn f) (e.fn m) (e.fn t) ↔ CompactData p a f m t)) ∧
        ∀ a f m t, CompactData p a f m t →
          (∀ x, ∃ y, lift s (tableMap (e.fn f) y) = tableMap (e.fn t) x) ∧
          (∀ x, M.mem (cls (tableMap (e.fn t) x)) B) ∧
          ∀ n x y, Accuracy (e.fn m) n x y (tableMap (e.fn t) x) (tableMap (e.fn t) y) := by
  obtain ⟨J,s,r,b,d,c,w,hit,q⟩ := lifting_transfer.{u,v} ad h
  refine ⟨J,s,r,b,d,c,w,hit,?_⟩
  intro I e p eq
  obtain ⟨_,de,comp,ct,red,ra⟩ := q I e p eq
  subst r
  refine ⟨⟨decoded_sets p,?_,de,?_,ct,red,ra⟩,comp,
    fun _ _ _ _ da df dm dt => e.compact_iff d.1 c w da df dm dt,?_⟩
  · rintro j x ⟨v,hv,hx⟩
    exact ⟨lo v,fun _ g => ⟨v,hv,hx.transfer g (refl _)⟩⟩
  · intro x hx y
    have a := (c.domain _).mp ((e.open_set _ _).mpr hx)
    rw [← e.decodes,c.exact d.1 a,← comp x hx]
    exact ⟨fun eq' => Real.ext (e.inj (congrArg Real.v eq')),congrArg _⟩
  rintro a f m t ⟨hp,ht,rp,rt,meet,sub,acc⟩
  exact (e.family_up b d c hp ht rp rt meet sub acc).2.2.2.2.2

end IU823FO.CM642
