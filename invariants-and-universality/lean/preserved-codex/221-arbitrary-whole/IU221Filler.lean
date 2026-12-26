import IU221Lower
open IU16410 IU823FO IU821FO IU222FO
noncomputable section
namespace IU221FO
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 2400000
set_option maxRecDepth 5000
variable {Γ : Type u} {A : Ctx M Γ}
variable {f g : Γ → M.obj} {i j k : Γ → N M} {x y : Γ → Real M}
variable {I e a Y F H : M.obj}


variable {W C : Real M} {p n b m : N M}

theorem low_index (i : N M) : lo i ≤ i := by
  rcases (pick_iff 0 (fun a => ∃ b, cp a b = i) (lo i)).mp rfl with ⟨⟨b,t⟩,_⟩|⟨t,_⟩
  · exact ll (cpL _ b) (.inl t)
  · rw [t]; exact zle _

def delta (p : N M) := clip (lo p) (unword p)
def perturb (p : N M) (z : Real M) := blend (lo p) (delta p) z
def offset (p : N M) (x y : Real M) := blend (lo p) (addBits x (delta p)) y

theorem perturb_prefix (p : N M) (z : Real M) : InCyl (perturb p z) p := by
  intro i h
  rw [perturb,blend_bit,ite_eq_left (llt (low_index _) h),delta,clip_bit,ite_eq_left h]
  exact unword_cyl _ _ h

theorem perturb_ext (p : N M) (z : Real M) (m : N M) :
    ∃ q, Freeze p q ∧ m ≤ lo q ∧ Agree (unword q) (perturb p z) m := by
  let k := S (plus (lo p) m)
  let q := Cyl (perturb p z) k
  have l : m ≤ k := ll (leQ _ _) (.inr (next _))
  have e : lo q = k := lo_tab _ _
  have u := agreeCyl (a:=perturb p z) (n:=k) (unword_cyl q)
  refine ⟨q,⟨ext_cyl (perturb_prefix p z) (llt (leP _ _) (next _)),?_⟩,
    e.symm ▸ l,rev (u.mono l)⟩
  intro i a t h
  rw [← unword_cyl q i t,← u i (by rwa [← e]),perturb,blend_bit,ite_eq_left h,
    delta,clip_bit,ite_eq_right (nlt a)]

def Lower (W C : Real M) (n p b : N M) :=
  ∀ q, Freeze p q → pow (lo q) < stretch (size (Trial W C n (lo q) (unword q)) (lo q)) b

theorem perturb_gt (h : Lower W C n p b) (z : Real M) (m : N M) :
    pow m < stretch (size (Trial W C n m (perturb p z)) m) b := by
  obtain ⟨q,f,l,a⟩ := perturb_ext p z m
  exact preserve_lower (trialR _ _ _ _ _) (trialR _ _ _ _ _) (trialL _ _ _ _ _) l
    (fun x r => test_move (fun _ _ => rfl) (add_move (fun _ _ => rfl) a)
      (test_down l r)) (h q f)

theorem offset_eq (p : N M) (z x : Real M) :
    addBits x (perturb p z) = offset p x (addBits z x) := by
  apply Real.by_bit
  intro i
  rw [offset,perturb,add_comm z x,blend_bit,add_bit,blend_bit]
  split <;> rw [add_bit]

theorem offset_move (p : N M) {x y z w : Real M} (h : Agree x y m) (d : Agree z w m) :
    Agree (offset p x z) (offset p y w) m :=
  blend_move _ (add_move h (fun _ _ => rfl)) d

def Check (W C : Real M) (n p m : N M) (y x : Real M) :=
  test W C n m x (offset p x y)

theorem checkD (W C : Real M) (n p : N M) (a : Num A i) (u : RV A x) (v : RV A y) :
    D A (fun t => Check W C n p (i t) (x t) (y t)) :=
  testD W C (Num.const _) a v (blendD (Num.const _) (addD v (RV.const _)) u)

theorem check_screen (W C : Real M) (n p : N M) (y : Real M) :
    Screen (fun m => Check W C n p m y) :=
  ⟨fun i x => checkD W C n p i (RV.const y) x,
    fun _ _ l _ => test_down l,
    fun _ _ _ t => test_move t (offset_move _ t (fun _ _ => rfl))⟩

def Heavy (W C : Real M) (n p k m : N M) (y : Real M) :=
  pow m < stretch (size (Check W C n p m y) m) k

theorem heavy_level (ad : AD M) (h : Lower W C n p b) (m : N M) :
    ∃ y, Heavy W C n p (S b) m y := by
  apply Classical.byContradiction
  intro bad
  have a : Region M (fun _ => True) := by
    intro Γ A x u
    exact ((Num.const (A:=A) (0:N M)).eq (Num.const _)).congr (fun _ => iff_of_true rfl trivial)
  have le := average (B:=fun _ => True) (n:=m) (b:=b) (k:=S b)
    (P:=fun z => Trial W C n m (perturb p z)) (Q:=Check W C n p m)
    (L:=addBits) (R:=fun _ x => x) ad a (fun _ _ _ => id)
    (fun z x => trialD W C (Num.const _) (Num.const _)
      (blendD (Num.const _) (RV.const _) z) x)
    (fun z x => checkD W C n p (Num.const _) z x)
    (fun _ => trialL _ _ _ _ _)
    (fun z _ => .inr (perturb_gt h z m))
    (fun y => (total _ _).resolve_right (fun g => bad ⟨y,g⟩)) addD (fun _ x => x)
    (fun z x y _ r l => by
      unfold Trial at r
      rw [offset_eq] at r
      exact test_move (fun _ _ => rfl) (offset_move _ (fun _ _ => rfl) l) r)
    (fun _ _ _ _ l g => ⟨add_cancel l g,g⟩)
  rw [size_all,stretch_s] at le
  have t := strictR (stretch (pow m) b) (stretch_lt b (pow_pos m))
  rw [zero_stretch,p0] at t
  exact nlt le t

theorem heavy_screen (W C : Real M) (n p k : N M) : Screen (Heavy W C n p k) := by
  constructor
  · intro Γ A i x a u
    have z := size_param (P:=fun t => Check W C n p (i t) (x t)) a
      (checkD W C n p a.up.up u.up.up (RV.view (V.last _)))
    exact (stretchD (Num.const _) a).lt (stretchD z (Num.const _))
  constructor
  · intro i j l y t
    have g := check_screen W C n p y
    exact preserve_lower (g.region i) (g.region j) (g.2.2 i) l (g.2.1 i j l) t
  intro i x y l t
  exact tll t (stretch_mono _ (size_mono ((check_screen W C n p x).region i)
    ((check_screen W C n p y).region i) i
    (fun _ => test_move (fun _ _ => rfl) (offset_move _ (fun _ _ => rfl) l))))

theorem fixed_filler (ad : AD M) (h : Lower W C n p b) :
    ∃ y U : Real M, Large U (S b) ∧ ∀ x, ¬OpenAt U 0 x → ∀ m, Check W C n p m y x := by
  have d := heavy_screen W C n p (S b)
  obtain ⟨y,e⟩ := nested d.1 d.2.1 d.2.2 (heavy_level ad h)
  exact ⟨y,screen_large (check_screen W C n p y) e⟩

end IU221FO
