import RR.ModelPredict
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace RR.Internal
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 2200000
set_option maxRecDepth 4500
variable {Γ : Type u} {A : Ctx M Γ} {x y z r W : Real M} {i j k n m s e : N M}

open Computes IU8114.Finite
variable {a b c d f : Fn M} {t l : N M}

theorem lo_le (t : N M) : lo t ≤ t := by
  have e := (pick_iff (0 : N M) (fun a => ∃ b, cp a b = t) (lo t)).mp rfl
  rcases e with ⟨⟨b,l⟩,_⟩|⟨p,_⟩
  · exact ll (cpL _ b) (.inl l)
  rw [p];exact zle _

def Found (x : Real M) (i s : N M) := ∃ t, t < s ∧ HaltCert x i t
def bitAt (x : Real M) (e s i : N M) := if Found x (cp e i) s then (1:N M) else 0
def ruleAt (x : Real M) (e s t a i v : N M) :=
  if lo a = 0 then v = bitAt x e s i else Rule x t a i v
def ok (x : Real M) (e s t : N M) :=
  ∀ a i v, Row t a i v → ruleAt x e s t a i v

theorem foundPC (u : Computes (bit x) a) (v : Computes (bit x) b) :
    Check (bit x) (fun i => Found x (a i) (b i)) :=
  checkSome (T:=fun i t => HaltCert x (a i) t) (certPC (u.ap ident.left) ident.right) v

theorem bitPC (e : N M) (u : Computes (bit x) a) (v : Computes (bit x) b) :
    Computes (bit x) (fun i => bitAt x e (a i) (b i)) :=
  (foundPC ((kon e).pair v) u).choose (kon 1) (kon 0)

theorem ruleAtPC (e : N M) (u : Computes (bit x) a) (v : Computes (bit x) b)
    (z : Computes (bit x) c) (g : Computes (bit x) d) (m : Computes (bit x) f) :
    Check (bit x) (fun i => ruleAt x e (a i) (b i) (c i) (d i) (f i)) :=
  selectPC (Check.eq z.left (kon 0)) (Check.eq m (bitPC e u g)) (rulePC v z g m)

theorem okPC (e : N M) (u : Computes (bit x) a) (v : Computes (bit x) b) :
    Check (bit x) (fun i => ok x e (a i) (b i)) := by
  apply Check.congr (P:=fun z => ∀ j, j < lo (b z) → ∀ i, i < lo (b z) →
    ∀ y, y < lo (b z) → Row (b z) j i y → ruleAt x e (a z) (b z) j i y)
  · apply checkEvery _ v.left
    apply checkEvery _ (v.ap ident.left).left
    apply checkEvery _ (v.ap ident.left.left).left
    have p := v.ap ident.left.left.left
    exact impliesPC (rowPC p ident.left.left.right ident.left.right ident.right)
      (ruleAtPC e (u.ap ident.left.left.left) p ident.left.left.right ident.left.right ident.right)
  exact fun _ => ⟨fun h e i y p => h e (range_row p).1 i (range_row p).2.1 y
    (range_row p).2.2 p,fun h e _ i _ y _ => h e i y⟩

theorem ok_iff (h : ∀ i, i < lo t → bitAt x e s i = bit y i) :
    ok x e s t ↔ Verified y t := by
  have w (a i v : N M) (l : Row t a i v) : ruleAt x e s t a i v ↔ Rule y t a i v := by
    by_cases u : lo a = 0
    · simp only [ruleAt,Rule,u,ite_true,h i (range_row l).2.1]
    simp only [ruleAt,Rule,u,ite_false]
  exact ⟨fun b a i v l => (w a i v l).mp (b a i v l),
    fun b a i v l => (w a i v l).mpr (b a i v l)⟩

def matchAt (x : Real M) (e c i v s t : N M) := ok x e s t ∧ Row t c i v
def PredictOne (x : Real M) (e c s i : N M) :=
  ∃ t, t < s ∧ matchAt x e c i 1 s t ∧ ∀ j, j < t → ¬ matchAt x e c i 0 s j
def guess (x : Real M) (e c : N M) (p : N M) :=
  if PredictOne x e c (lo p) (hi p) then (1:N M) else 0

theorem matchPC (e c v : N M) (u : Computes (bit x) a) (g : Computes (bit x) b)
    (h : Computes (bit x) d) :
    Check (bit x) (fun i => matchAt x e c (a i) v (b i) (d i)) :=
  (okPC e g h).both (rowPC h (kon c) u (kon v))

theorem guessPC (x : Real M) (e c : N M) : Computes (bit x) (guess x e c) := by
  have f : Check (bit x) (fun p => PredictOne x e c (lo p) (hi p)) := by
    unfold PredictOne
    apply checkSome _ ident.left
    apply Check.both (matchPC e c 1 ident.left.right ident.left.left ident.right)
    apply checkEvery _ ident.right
    exact (matchPC e c 0 ident.left.left.right ident.left.left.left ident.right).neg
  exact f.choose (kon 1) (kon 0)

theorem stable {c : N M} (u : Implements y c (bit r)) (b : t < s)
    (z : Verified y t) (v : Row t c i (bit r i))
    (p : ∀ j, j < t → bitAt x e s j = bit y j) :
    guess x e c (cp s i) = bit r i := by
  have g {l : N M} (a : l ≤ t) : ok x e s l ↔ Verified y l :=
    ok_iff (fun j h => p j (tll h (ll (lo_le _) a)))
  have w : matchAt x e c i (bit r i) s t := ⟨(g (refl t)).mpr z,v⟩
  have f : PredictOne x e c s i ↔ bit r i = 1 := by
    constructor
    · rintro ⟨l,_,⟨h,d⟩,q⟩
      rcases total l t with a|a
      · exact u.read ((g a).mp h) d
      apply Classical.byContradiction
      intro ne
      have zero : bit r i = 0 := by
        unfold bit
        split
        · rename_i t; exact (ne (bit_one.mpr t)).elim
        rfl
      rw [zero] at w
      exact q t a w
    intro d
    rw [d] at w
    refine ⟨_,b,w,?_⟩
    rintro j l ⟨h,a⟩
    exact nz (d.symm.trans (u.read ((g (.inr l)).mp h) a))
  simp only [guess,lo_cp,hi_cp,f]
  unfold bit
  split
  · simp
  simp [Ne.symm nz]
end RR.Internal
