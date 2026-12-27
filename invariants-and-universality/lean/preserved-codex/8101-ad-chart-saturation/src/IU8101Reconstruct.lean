import IU8101Metric
import IU823Codes

/-! Range of the original code. All quantifiers in the tests apart
from membership in the metric tables range over the model's omega. -/
open IU16410 IU823FO
noncomputable section
namespace IU8101.FO
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
set_option maxHeartbeats 1800000
set_option maxRecDepth 4500

def HasHit (M : Model.{u}) (r : M.obj) :=
  ∀ n : N M, ∃ j : N M, M.mem (cp n j).v r

def Chosen (M : Model.{u}) (r : M.obj) (n j : N M) :=
  Machine.Smallest (fun i => M.mem (cp n i).v r) j

def index (M : Model.{u}) (r : M.obj) (n : N M) :=
  pick 0 (Chosen M r n)

def approx (M : Model.{u}) (c r : M.obj) (n : N M) :=
  read M c (index M r n).v

theorem indexN {r : Γ → M.obj} {n : Γ → N M} (d : V A r) (h : Num A n) :
    Num A (fun z => index M (r z) (n z)) := by
  unfold index Chosen Machine.Smallest
  apply Num.pick
  fd

theorem chosen_at {r : M.obj} (h : HasHit M r) (n : N M) :
    Chosen M r n (index M r n) := by
  obtain ⟨i,t⟩ := Machine.least (P:=fun j => M.mem (cp n j).v r) (by fd) (h n)
  have e : index M r n = i := pick_spec (p:=Chosen M r n) t (fun _ v => Machine.Smallest.eq v t)
  rw [e]
  exact t

theorem approx_sequence (M : Model.{u}) (c r : M.obj) :
    ∃ s, On M M.omega s ∧ ∀ i : N M, read M s i.v = approx M c r i := by
  have k := tab_spec M.omega ((V.const c).rd (indexN (V.const r) (Num.norm (V.root M))).v)
  refine ⟨_,k.1,fun i => ?_⟩
  rw [k.2 i.v i.ok,asN_v]
  rfl

def NearTest (M : Model.{u}) (d c r : M.obj) :=
  ∀ n : N M, ∃ k : N M, ∀ i j : N M, k ≤ i → k ≤ j →
    ∃ a b : N M, Chosen M r i a ∧ Chosen M r j b ∧
      Close M d n (read M c a.v) (read M c b.v)

def MarginTest (M : Model.{u}) (R c r : M.obj) (n j : N M) :=
  ∃ g b k : N M, S b = scale 1 g ∧
    ∀ i : N M, k ≤ i → ∃ a : N M, Chosen M r i a ∧
      Below M R (plus n g) b (read M c a.v) (read M c j.v)

def RangeTest (M : Model.{u}) (d c R r : M.obj) :=
  HasHit M r ∧ NearTest M d c r ∧
    ∀ k : N M, M.mem k.v r ↔ MarginTest M R c r (lo k) (hi k)

variable {Y d c R r x : M.obj}

theorem near_iff (h : HasHit M r) (d c : M.obj) :
    NearTest M d c r ↔ Cauchy M d (approx M c r) := by
  constructor
  · intro t n
    obtain ⟨k,g⟩ := t n
    refine ⟨k,fun i j u v => ?_⟩
    obtain ⟨a,b,ha,hb,w⟩ := g i j u v
    rw [Machine.Smallest.eq ha (chosen_at h i), Machine.Smallest.eq hb (chosen_at h j)] at w
    exact w
  · intro t n
    obtain ⟨k,g⟩ := t n
    exact ⟨k,fun i j u v => ⟨_,_,chosen_at h i,chosen_at h j,g i j u v⟩⟩

theorem margin_test_iff (h : HasHit M r) (R c : M.obj) (n j : N M) :
    MarginTest M R c r n j ↔ Margin M R n (approx M c r) (read M c j.v) := by
  constructor
  · rintro ⟨g,b,k,e,t⟩
    refine ⟨g,b,k,e,fun i hi => ?_⟩
    obtain ⟨a,ha,hb⟩ := t i hi
    rw [Machine.Smallest.eq ha (chosen_at h i)] at hb
    exact hb
  · rintro ⟨g,b,k,e,t⟩
    exact ⟨g,b,k,e,fun i hi => ⟨_,chosen_at h i,t i hi⟩⟩

theorem hit_code (p : Polish M Y d c R) (hx : M.mem x Y) :
    HasHit M (code M d c x) := by
  intro n
  obtain ⟨j,b⟩ := p.dense.2.2.1 x hx n
  exact ⟨j,(code_bit _ _ _ _ _ _).mpr b⟩

theorem code_tends (p : Polish M Y d c R) (hx : M.mem x Y) :
    Tends M d (approx M c (code M d c x)) x := by
  intro n
  refine ⟨n,fun i hi => ?_⟩
  have b := (chosen_at (hit_code p hx) i).1
  exact p.dist.antitone hx (p.dense.2.1 _) hi ((code_bit _ _ _ _ _ _).mp b)

theorem bit_limit (p : Polish M Y d c R) (hx : M.mem x Y) (h : HasHit M r)
    (l : Tends M d (approx M c r) x) (n j : N M) :
    MarginTest M R c r n j ↔ Close M d n x (read M c j.v) :=
  (margin_test_iff h _ _ _ _).trans
    (p.dist.margin_iff (fun i => p.dense.2.1 (index M r i)) hx (p.dense.2.1 j) l n).symm

theorem code_passes (p : Polish M Y d c R) (hx : M.mem x Y) :
    RangeTest M d c R (code M d c x) := by
  have hit := hit_code p hx
  have lim := code_tends p hx
  refine ⟨hit,(near_iff hit _ _).mpr ?_,fun k => ?_⟩
  · intro n
    obtain ⟨k,t⟩ := lim (S n)
    refine ⟨k,fun i j hi hj => ?_⟩
    have a := p.dense.2.1 (index M (code M d c x) i)
    have b := p.dense.2.1 (index M (code M d c x) j)
    exact p.dense.2.2.2.2 n _ _ x a b hx (p.dist.flip hx a (t _ hi)) (p.dist.flip hx b (t _ hj))
  · rw [mem_code,and_iff_right k.ok,asN_v,bit_limit p hx hit lim]

theorem reconstruct (p : Polish M Y d c R) (s : Real M) (h : RangeTest M d c R s.v) :
    ∃ x, M.mem x Y ∧ Tends M d (approx M c s.v) x ∧ s.v = code M d c x := by
  obtain ⟨a,ha,k⟩ := approx_sequence M c s.v
  have eq : (fun i : N M => read M a i.v) = approx M c s.v := funext k
  have comp := p.complete a ha (fun i => by rw [k]; exact p.dense.2.1 (index M s.v i))
  rw [eq] at comp
  obtain ⟨z,hz,l⟩ := comp ((near_iff h.1 _ _).mp h.2.1)
  refine ⟨z,hz,l,congrArg Real.v (Real.by_mem (s:=⟨_,code_real M d c z⟩) (r:=s) ?_)⟩
  intro i
  change M.mem i.v s.v ↔ M.mem i.v (code M d c z)
  rw [h.2.2,bit_limit p hz h.1 l,mem_code,and_iff_right i.ok,asN_v]

theorem range_iff (p : Polish M Y d c R) (s : Real M) :
    RangeTest M d c R s.v ↔ ∃ x, M.mem x Y ∧ s.v = code M d c x := by
  constructor
  · intro h
    obtain ⟨x,hx,_,e⟩ := reconstruct p s h
    exact ⟨x,hx,e⟩
  · rintro ⟨x,hx,e⟩
    rw [e]
    exact code_passes p hx

end IU8101.FO
