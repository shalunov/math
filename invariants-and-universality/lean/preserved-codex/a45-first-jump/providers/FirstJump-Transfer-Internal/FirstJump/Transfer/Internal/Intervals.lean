import FirstJump.Transfer.Internal.Arithmetic
import J821Approx

/-! Half-open intervals on a common binary mesh, measured in mesh units.
All families below may have nonstandard internal length. -/
open IU16410 IU823FO IU821FO
noncomputable section
namespace FirstJump.Transfer.Internal
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 2400000
set_option maxRecDepth 4500

variable {Γ : Type u} {A : Ctx M Γ} {a b c : Γ → N M}
  {i j u v m n : N M} {p q : N M → Prop} {f : Fn M}

/-- A coded subset of a model-finite interval. -/
theorem mask (h : LocalPred M p) : ∃ t : Real M, ∀ i, bit t i = 1 ↔ p i := by
  obtain ⟨b,r⟩ := sep M.omega (h (Num.norm (V.root M)))
  refine ⟨⟨b,fun z hz => ((r z).mp hz).1⟩,fun i => ?_⟩
  rw [bit_one]
  change M.mem i.v b ↔ p i
  rw [r,asN_v,and_iff_right i.ok]

theorem maximum (hp : LocalPred M p) (b : Bounded p)
    (h : Inside f) (e : ∃ i, p i) : ∃ i, p i ∧ ∀ j, p j → f j ≤ f i := by
  let g := fun n => ∃ j, p j ∧ n ≤ f j
  have d : LocalPred M g := by
    intro Δ B n t
    apply D.exN
    have a := Num.norm (V.last B)
    exact (hp a).and (t.up.le ((FnV.fixed h).call a))
  obtain ⟨s,b⟩ := b
  obtain ⟨l,r⟩ := finite_bound h s
  have u : Bounded g := by
    refine ⟨S l,?_⟩
    rintro _ ⟨j,a,c⟩
    exact ltS.mpr (ll c (r j (b j a)))
  obtain ⟨z,w⟩ := e
  obtain ⟨n,⟨i,v,t⟩,a⟩ := max_index d ⟨z,w,zle _⟩ u
  exact ⟨i,v,fun j q => (total _ _).resolve_right fun f =>
    a ⟨j,q,Sle.mpr (llt t f)⟩⟩

theorem card_less (a : Card p m) (b : Card q n)
    (e : ∀ i, p i → q i) (d : q j) (u : ¬p j) : m < n := by
  have s := a.insert (Q:=fun x => p x ∨ x = j) u (fun _ => Iff.rfl)
  exact Sle.mp (s.subset b fun i t => t.elim (e i) (fun r => r.symm ▸ d))

def band (x d t : N M) := x ≤ t ∧ t < plus x d
theorem bandD (x : Num A a) (d : Num A b) (t : Num A c) :
    D A (fun z => band (a z) (b z) (c z)) :=
  (x.le t).and (t.lt (x.add d))
theorem bandL (x d : N M) : LocalPred M (band x d) :=
  fun w => bandD (Num.const _) (Num.const _) w

theorem card_initial (n : N M) : Card (fun z => z < n) n := by
  apply Lists.card (f:=id) _ (graph_exists (Num.norm (V.root M)))
  exact ⟨fun _ _ _ _ h => h,fun x => ⟨fun h => ⟨x,h,rfl⟩,fun ⟨_,h,e⟩ => e ▸ h⟩⟩

theorem card_band (x d : N M) : Card (band x d) d := by
  apply (card_initial d).map (f:=plus x) (graph_exists ((Num.const _).add (Num.norm (V.root M))))
    (fun _ _ _ _ h => cancel h)
  intro y
  constructor
  · rintro ⟨u,v⟩
    obtain ⟨a,rfl⟩ := apart u
    exact ⟨a,(total d a).resolve_left (fun t => nlt (monoR _ t) v),rfl⟩
  rintro ⟨a,t,rfl⟩
  exact ⟨leP _ _,strictR _ t⟩

def three (n : N M) := plus (plus n n) n
def six (n : N M) := three (plus n n)
theorem threeD (h : Num A a) : Num A (fun t => three (a t)) := (h.add h).add h
theorem sixD (h : Num A a) : Num A (fun t => six (a t)) := threeD (h.add h)
theorem three_mono (h : m ≤ n) : three m ≤ three n := sum_mono (sum_mono h h) h

theorem six_stretch (a k : N M) : six (stretch a k) = stretch (six a) k := by
  simp only [six,three,stretch_add]
theorem six_add (a b : N M) : six (plus a b) = plus (six a) (six b) := by
  simp only [six,three,plus_eq]
  grind
theorem six_le_eight (n : N M) : six n ≤ stretch n (S (S 1)) := by
  have h := zle n
  simp only [six,three,show (1:N M) = S 0 from rfl,stretch_s,stretch_zero,plus_eq]
  grind

/-- The measured cluster may extend to the left of zero. Translating
it right by d embeds its nonnegative part into a band of length 3d. -/
def tripleBand (y d z : N M) := band y (three d) (plus z d)
theorem tripleL (y d : N M) : LocalPred M (tripleBand y d) :=
  fun z => bandD (Num.const _) (Num.const _) (z.add (Num.const _))
theorem triple_card (y d : N M) : Card (tripleBand y d) (count (tripleBand y d)) :=
  counted (tripleL _ _) ⟨plus y (three d),fun _ t => llt (leP _ _) t.2⟩
theorem triple_le (y d : N M) : count (tripleBand y d) ≤ three d := by
  apply (triple_card _ _).le (card_band y (three d))
    (f:=fun z => plus z d) (graph_exists ((Num.norm (V.root M)).add (Num.const _))) (fun _ => id)
  intro a b _ _ eq
  rw [comm a,comm b] at eq
  exact cancel eq

def touches (x d z e : N M) := x < plus z e ∧ z < plus x d
theorem touchesL {x d : Fn M} (a : Inside x) (b : Inside d) (i : N M) :
    LocalPred M (fun j => touches (x i) (d i) (x j) (d j)) := fun j =>
  ((Num.const _).lt (((FnV.fixed a).call j).add ((FnV.fixed b).call j))).and
    (((FnV.fixed a).call j).lt (Num.const _))

theorem apart_bands {x d z e t : N M} (a : band x d t) (b : band z e t) :
    touches x d z e := ⟨llt a.1 b.2,llt b.1 a.2⟩

/-- Monotonicity and the slope bound, in units of 2^(-n). -/
def Ordered (k : N M) (x y : Fn M) (p : N M → Prop) :=
  ∀ i j, p i → p j → x i ≤ x j →
    y i ≤ y j ∧ plus (y j) (stretch (x i) k) ≤ plus (y i) (stretch (x j) k)

theorem cluster {x d y : Fn M} {k t : N M} (ho : Ordered k x y p)
    (a : p i) (b : p j) (r : d j ≤ d i)
    (h : touches (x i) (d i) (x j) (d j)) (u : band (y j) (stretch (d j) k) t) :
    tripleBand (y i) (stretch (d i) k) t := by
  have r' := stretch_mono k r
  have h₁ := stretch_lt k h.1
  have h₂ := stretch_lt k h.2
  rw [stretch_add] at h₁ h₂
  have z := zle (stretch (d i) k)
  unfold band at u
  unfold tripleBand band three
  rcases total (x i) (x j) with l|l
  · have v := ho _ _ a b l
    simp only [plus_eq] at u h₁ h₂ v ⊢
    grind
  have v := ho _ _ b a (le_of_lt l)
  simp only [plus_eq] at u h₁ h₂ v ⊢
  grind

end FirstJump.Transfer.Internal
