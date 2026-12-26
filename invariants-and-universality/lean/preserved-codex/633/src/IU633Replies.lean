import IU633Perfect
open IU16410 IU823FO IU823FO.Machine IU633FO.PerfectGame Classical
noncomputable section
namespace IU633FO.TailGame
universe u
variable {M : Model.{u}} {s : Fn M} {x y : Real M}
set_option maxHeartbeats 3000000
set_option maxRecDepth 3500

def leftBits (w i : N M) := bool (look (lo (hi w)) i)
def rightBits (w i : N M) := bool (look (hi (hi w)) i)
def agrees (w : N M) (x y : Real M) (i : N M) :=
  bit x i = leftBits w i ∧ bit y i = rightBits w i
def followsWord (w a b : N M) (i : N M) :=
  look a i = leftBits w i ∧ look b i = rightBits w i

def canPlay (s : Fn M) (x y : Real M) (n h w : N M) :=
  n ≤ lo w ∧ (∀ i, i < lo w → agrees w x y i) ∧
  ∀ i, lo w ≤ i → i < lo (answer s n h w) → agrees (answer s n h w) x y i
def possibleMove (s : Fn M) (n h a b : N M) :=
  ∃ w, n ≤ lo w ∧ lo w ≤ lo a ∧ lo w ≤ lo b ∧
    lo (answer s n h w) ≤ lo a ∧ lo (answer s n h w) ≤ lo b ∧
    (∀ i, i < lo w → followsWord w a b i) ∧
    ∀ i, lo w ≤ i → i < lo (answer s n h w) → followsWord (answer s n h w) a b i

theorem carry {w a b c d i : N M} (l : Pre a c) (r : Pre b d)
    (ha : i < lo a) (hb : i < lo b) (g : followsWord w a b i) : followsWord w c d i :=
  ⟨(l.2 _ ha).symm.trans g.1,(r.2 _ hb).symm.trans g.2⟩

theorem persist {n h a b c d : N M} (l : Pre a c) (r : Pre b d)
    (g : possibleMove s n h a b) : possibleMove s n h c d := by
  obtain ⟨w,t,u,v,j,k,h1,h2⟩ := g
  exact ⟨w,t,ll u l.1,ll v r.1,ll j l.1,ll k r.1,
    fun i a' => carry l r (tll a' u) (tll a' v) (h1 i a'),
    fun i e a' => carry l r (tll a' j) (tll a' k) (h2 i e a')⟩

theorem patchWord {u m k : N M} (hu : Bin u) (l : lo u ≤ m) (a : m ≤ k)
    (x : Real M) (hx : Begins u x) (r : Fn M) (hr : Inside r) :
    ∃ w, Bin w ∧ Pre u w ∧ lo w = k ∧ (∀ i, i < m → look w i = bit x i) ∧
      ∀ i, m ≤ i → i < k → look w i = bool (r i) := by
  let f i := if i < m then bit x i else bool (r i)
  have h : Inside f := graph_exists (by
    unfold f; apply Num.cond
    · fw
    · exact (FnV.fixed (bitIn x)).call (Num.norm (V.root M))
    · exact ((FnV.fixed hr).call (Num.norm (V.root M))).bool)
  have t (i) (hi : i < m) : look (tab k f) i = bit x i := by
    rw [look_tab h (tll hi a)]; unfold f; rw [ite_eq_left hi]
  refine ⟨tab k f,?_,⟨by rw [lo_tab]; exact ll l a,fun i hi =>
    (hx i hi).symm.trans (t i (tll hi l)).symm⟩,lo_tab _ _,t,?_⟩
  · intro i hi
    rw [lo_tab] at hi; rw [look_tab h hi]
    by_cases b : i < lo u
    · have eq := t i (tll b l)
      rw [look_tab h hi,hx i b] at eq
      rw [eq]; exact hu _ b
    unfold f bit IU823FO.bool
    split <;> split <;> first | exact .inl rfl | exact .inr rfl
  · intro i t' hi
    rw [look_tab h hi]; unfold f; rw [ite_eq_right (nlt t')]

theorem extendPair (s : Fn M) (n h u v : N M) (hu : Bin u) (hv : Bin v) :
    ∃ a b, Bin a ∧ Bin b ∧ Pre u a ∧ Pre v b ∧ possibleMove s n h a b := by
  obtain ⟨x,hx,_⟩ := overwrite hu (zero M)
  obtain ⟨y,hy,_⟩ := overwrite hv (zero M)
  let m := cp n (cp (lo u) (lo v))
  let w := cp m (cp (tab m (bit x)) (tab m (bit y)))
  let z := answer s n h w
  let k := cp m (lo z)
  have t : lo w = m := lo_cp _ _
  have mk : m ≤ k := cpL _ _
  have zk : lo z ≤ k := cpR _ _
  obtain ⟨a,ha,l,la,f,g⟩ := patchWord hu (ll (cpL _ _) (cpR _ _)) mk x hx
    (fun i => look (lo (hi z)) i) (graph_exists (by fw))
  obtain ⟨b,hb,r,lb,f',g'⟩ := patchWord hv (ll (cpR _ _) (cpR _ _)) mk y hy
    (fun i => look (hi (hi z)) i) (graph_exists (by fw))
  refine ⟨a,b,ha,hb,l,r,w,by rw [t]; exact cpL _ _,by rw [t,la]; exact mk,
    by rw [t,lb]; exact mk,by rw [la]; exact zk,by rw [lb]; exact zk,?_,?_⟩
  · intro i e
    rw [t] at e
    simp only [followsWord,leftBits,rightBits,w,lo_cp,hi_cp,f i e,f' i e,
      look_tab (bitIn x) e,look_tab (bitIn y) e,bit_bool,and_self]
  · intro i j e
    rw [t] at j
    exact ⟨g _ j (tll e zk),g' _ j (tll e zk)⟩

theorem denseReplies (hs : Inside s) :
    ∃ G, DensePairs M G ∧ ∀ x y : Real M, PassPair G x y →
      ∀ n h, ∃ w, canPlay s x y n h w := by
  let P (z : M.obj) := let i := asN M z
    possibleMove s (lo (lo i)) (hi (lo i)) (lo (hi i)) (hi (hi i))
  have d : D (base M) P := by
    unfold P possibleMove followsWord leftBits rightBits answer
    obtain ⟨_,rfl⟩ := hs.repr
    fw
  obtain ⟨G,h⟩ := sep M.omega d
  have test (n a b : N M) : Hit G n (cp a b) ↔ possibleMove s (lo n) (hi n) a b := by
    unfold Hit; rw [h,and_iff_right (cp n (cp a b)).ok]
    simp only [P,asN_v,lo_cp,hi_cp]
  refine ⟨G,⟨fun _ hz => ((h _).mp hz).1,?_⟩,?_⟩
  · intro n u v hu hv
    obtain ⟨a,b,ha,hb,l,r,t⟩ := extendPair s (lo n) (hi n) u v hu hv
    exact ⟨a,b,ha,hb,l,r,fun _ _ _ _ g j => (test _ _ _).mpr (persist g j t)⟩
  intro x y p n j
  obtain ⟨a,b,q⟩ := p (cp n j)
  have e := (test _ _ _).mp q
  rw [lo_cp,hi_cp] at e
  obtain ⟨w,t,u,v,l,r,g,k⟩ := e
  rw [lo_tab] at u v l r
  have eq {i z} (ha : i < a) (hb : i < b) (f : followsWord z (tab a (bit x)) (tab b (bit y)) i) :
      agrees z x y i := by
    unfold followsWord at f
    rw [look_tab (bitIn x) ha,look_tab (bitIn y) hb] at f
    exact f
  exact ⟨w,t,fun i a' => eq (tll a' u) (tll a' v) (g i a'),
    fun i l' a' => eq (tll a' l) (tll a' r) (k i l' a')⟩
end IU633FO.TailGame
