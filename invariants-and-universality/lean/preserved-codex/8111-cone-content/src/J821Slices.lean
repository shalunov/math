import J821Danger
open IU16410 IU823FO
noncomputable section
namespace IU821FO
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 1200000
set_option maxRecDepth 3500
variable {Γ : Type u} {A : Ctx M Γ}
variable {f g : Γ → M.obj} {i j k : Γ → N M} {x y : Γ → Real M}

def Region (M : Model.{u}) (P : Real M → Prop) :=
  ∀ {Γ : Type u} {A : Ctx M Γ} {x : Γ → Real M}, RV A x → D A (fun t => P (x t))
def Local (n : N M) (P : Real M → Prop) :=
  ∀ a b, Agree a b n → P a → P b
def slice (P : Real M → Prop) (n w : N M) := ∃ a : Real M, w = Cyl a n ∧ P a
def size (P : Real M → Prop) (n : N M) := count (slice P n)
def stage (B : Real M) (j n : N M) (a : Real M) :=
  ∃ w, lo w ≤ n ∧ Mark B j w ∧ InCyl a w

variable {P Q T : Real M → Prop} {B : Real M} {n m j : N M}

theorem stageD (a : RV A x) (b : Num A i) (c : Num A k) (e : RV A y) :
    D A (fun t => stage (x t) (i t) (k t) (y t)) := by
  apply D.exN
  let w := Num.norm (V.last A)
  exact (w.lo.le c.up).and ((markD a.up b.up w).and (inCylD e.up w))

theorem stageR (B : Real M) (j n : N M) : Region M (stage B j n) :=
  fun a => stageD (RV.const _) (Num.const _) (Num.const _) a
theorem stageL (B : Real M) (j n : N M) : Local n (stage B j n) :=
  fun _ _ h ⟨w,u,b,c⟩ => ⟨w,u,b,c.transfer (h.mono u)⟩

theorem stage_mono (l : m ≤ n) (a : Real M) : stage B j m a → stage B j n a :=
  fun ⟨w,u,b,c⟩ => ⟨w,ll u l,b,c⟩
theorem stage_open (a : Real M) : stage B j n a → OpenAt B j a :=
  fun ⟨w,_,b,c⟩ => ⟨w,b,c⟩
theorem covered (B a : Real M) (j : N M) : OpenAt B j a ↔ ∃ n, stage B j n a :=
  ⟨fun ⟨w,m,h⟩ => ⟨lo w,w,refl _,m,h⟩,fun ⟨_,r⟩ => stage_open _ r⟩

theorem sliceD (h : Region M P) (b : Num A i) (c : Num A k) :
    D A (fun t => slice P (i t) (k t)) := by
  apply D.exR
  let u := RV.view (V.last A)
  exact (c.up.eq (cylD u b.up)).and (h u)

theorem slice_local (h : Region M P) (n : N M) : LocalPred M (slice P n) :=
  fun u => sliceD h (Num.const _) u

theorem sizeD (h : Region M P) (a : Num A i) : Num A (fun t => size P (i t)) :=
  countD (P:=fun t => slice P (i t)) (sliceD h a.up (Num.norm (V.last _)))

theorem size_card (h : Region M P) (n : N M) : Card (slice P n) (size P n) :=
  finite_level (slice_local h n) (n:=n) fun _ ⟨a,e,_⟩ => ⟨a,e⟩
theorem size_le (h : Region M P) (n : N M) : size P n ≤ pow n :=
  (size_card h n).subset (level_count n) (fun _ ⟨a,e,_⟩ => ⟨a,e⟩)

theorem from_slice (l : Local n P) {a : Real M} (h : slice P n (Cyl a n)) : P a := by
  obtain ⟨b,r,t⟩ := h
  have u : InCyl a (Cyl b n) := by rw [← r]; exact own _ _
  exact l _ _ (agreeCyl u) t

theorem size_mono (p : Region M P) (q : Region M Q) (n : N M)
    (sub : ∀ a, P a → Q a) : size P n ≤ size Q n :=
  (size_card p n).subset (size_card q n) (fun _ ⟨a,e,v⟩ => ⟨a,e,sub _ v⟩)

theorem size_add (p : Region M P) (q : Region M Q) (l : Local n P)
    (dis : ∀ a, P a → Q a → False) (e : ∀ a, T a ↔ P a ∨ Q a) :
    size T n = plus (size P n) (size Q n) := by
  apply Card.value
  apply (size_card p n).add (size_card q n)
  · rintro _ h ⟨a,rfl,t⟩
    exact dis _ (from_slice l h) t
  · intro w; constructor
    · rintro ⟨a,rfl,r⟩
      exact ((e _).mp r).imp (fun a => ⟨_,rfl,a⟩) (fun a => ⟨_,rfl,a⟩)
    · rintro (⟨a,rfl,b⟩|⟨a,rfl,b⟩)
      · exact ⟨a,rfl,(e _).mpr (.inl b)⟩
      · exact ⟨a,rfl,(e _).mpr (.inr b)⟩

theorem size_succ (p : Region M P) (l : Local n P) :
    size P (S n) = plus (size P n) (size P n) := by
  have t (b : N M) : Inside (fun w => extend w b) := by
    apply graph_exists; unfold extend; fd
  have u (i) (h : slice P n i) : Level n i := by obtain ⟨_,rfl,_⟩ := h; exact ⟨_,rfl⟩
  apply Card.value
  refine twice (size_card p n) (t 0) (t 1)
    (fun i j a b e => (extend_inj (u i a) (u j b) e).1)
    (fun i j a b e => (extend_inj (u i a) (u j b) e).1)
    (fun i j a b e => nz (extend_inj (u i a) (u j b) e).2.symm) (fun x => ?_)
  constructor
  · rintro ⟨a,rfl,h⟩
    refine ⟨_,⟨a,rfl,h⟩,?_⟩
    rw [cyl_extend,bit]; split <;> simp
  · rintro ⟨_,⟨a,rfl,h⟩,r⟩
    have g (b : N M) (e : b = 0 ∨ b = 1) : slice P (S n) (extend (Cyl a n) b) := by
      obtain ⟨y,q⟩ := child (n:=n) (w:=Cyl a n) ⟨a,rfl⟩ e
      refine ⟨y,q,l _ _ ?_ h⟩
      rw [cyl_extend] at q
      have d := (extend_inj (n:=n) ⟨a,rfl⟩ ⟨y,rfl⟩ q).1
      exact agreeCyl (by rw [d]; exact own _ _)
    rcases r with rfl|rfl
    · exact g _ (.inl rfl)
    · exact g _ (.inr rfl)

theorem Local.upward (h : Local m P) (e : m ≤ n) : Local n P :=
  fun _ _ t => h _ _ (t.mono e)
theorem size_scale (p : Region M P) (l : Local m P) (k : N M) :
    size P (plus m k) = stretch (size P m) k := by
  apply D.ind (r:=fun i => size P (plus m i) = stretch (size P m) i) _ _ _ k
  · let i := Num.norm (V.root M)
    exact (sizeD p ((Num.const _).add i)).eq (stretchD (Num.const _) i)
  · simp
  · intro i e
    rw [ps,size_succ p (l.upward (leP _ _)),e,stretch_s]

end IU821FO

