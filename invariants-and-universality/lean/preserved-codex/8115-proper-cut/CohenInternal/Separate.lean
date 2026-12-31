import CohenInternal.Compact
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace CohenInternal
open LeastPredecessor.Internal
open Classical Computes RR.Internal FirstJump.Minima.Internal
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 3000000
set_option maxRecDepth 5000
variable {Γ : Type u} {C : Ctx M Γ} {o a b c f : Fn M}
variable {x y A B U V W r s K G : Real M} {i j k l n m d w v h t q : N M}
open IU8114.Finite

variable {P : N M → N M → Real M → Prop} {e : N M}
variable {X Y Z : Γ → Real M} {I J K₀ H L Q T : Γ → N M} {p : N M}

variable {F : Real M → N M → Prop}

def single (F : Real M → N M → Prop) :=
  ∀ B w v, F B w → F B v → w = v

def differs (e : N M) (V : Real M) (P : N M → N M → Real M → Prop)
    (i j t : N M) (x y : Real M) :=
  lo i = lo j ∨ P i t x ∨ P j t y ∨ clash e V t x y

theorem differsD (u : Stages A P) (e : N M) (V : Real M)
    (i : Num C I) (j : Num C J) (t : Num C T) (x : RV C X) (y : RV C Y) :
    D C (fun z => differs e V P (I z) (J z) (T z) (X z) (Y z)) :=
  (i.lo.eq j.lo).or ((stageVarD u i t x).or ((stageVarD u j t y).or (clashD e V t x y)))

theorem differs.grow (u : Stages A P) (g : differs e V P i j t x y) (a : t ≤ h) :
    differs e V P i j h x y :=
  g.imp id fun z => z.imp (u.grow _ _ _ a _) fun w =>
    w.imp (u.grow _ _ _ a _) (fun p => p.grow a)

theorem separate_pair (u : Stages A P) (v : compatible e V F P) (f : single F)
    (i j : N M) : ∃ t, ∀ x y, differs e V P i j t x y := by
  apply pair_stage (F:=differs e V P i j)
  · exact fun t x y => differsD u _ _ (Num.const _) (Num.const _) t x y
  · intro t x y r s b c g
    exact g.imp id fun z => z.imp (u.localAt _ _ _ _ b) fun w =>
      w.imp (u.localAt _ _ _ _ c) (fun p => p.move b c)
  · exact fun _ _ h _ _ g => differs.grow u g h
  intro x y
  by_cases a : ∃ t, P i t x
  · obtain ⟨t,h⟩ := a
    exact ⟨t,.inr (.inl h)⟩
  by_cases b : ∃ t, P j t y
  · obtain ⟨t,h⟩ := b
    exact ⟨t,.inr (.inr (.inl h))⟩
  obtain ⟨B,q,g⟩ := v i x (fun t h => a ⟨t,h⟩)
  obtain ⟨C,r,p⟩ := v j y (fun t h => b ⟨t,h⟩)
  by_cases l : B = C
  · subst C
    exact ⟨0,.inl (f _ _ _ g p)⟩
  obtain ⟨t,h⟩ := clash.exists q r l
  exact ⟨t,.inr (.inr (.inr h))⟩

theorem separate_batch (u : Stages A P) (v : compatible e V F P) (f : single F)
    (n : N M) : ∃ k, n ≤ k ∧ ∀ i j, i < n → j < n → ∀ x y, differs e V P i j k x y := by
  let T (p t : N M) := ∀ x y, differs e V P (lo p) (hi p) t x y
  have r : SeqDef M T := by
    intro Γ C I J p t
    apply D.allR;apply D.allR
    exact differsD u _ _ p.lo.up.up p.hi.up.up t.up.up
      (RV.view (IU823FO.V.last C)).up (RV.view (IU823FO.V.last C.up))
  obtain ⟨t,h⟩ := batch_bound r (fun _ _ _ l w x y => differs.grow u (w x y) l)
    (fun _ => separate_pair u v f _ _) (S (cp n n))
  refine ⟨plus t n,leQ _ _,?_⟩
  intro i j hi hj x y
  have q := h (cp i j) (ltS.mpr (cpMono (le_of_lt hi) (le_of_lt hj))) x y
  simp only [lo_cp,hi_cp] at q
  exact differs.grow u q (leP _ _)

def chosen (e : N M) (V : Real M) (P : N M → N M → Real M → Prop)
    (n k h : N M) (B : Real M) (w : N M) :=
  ∃ i x, i < n ∧ ¬P i h x ∧ trial e V B k h x ∧ lo i = w

theorem chosen_unique (u : Stages A P)
    (a : ∀ i j, i < n → j < n → ∀ x y, differs e V P i j k x y)
    (b : k ≤ h) (g : Agree B G k) (q : chosen e V P n k h B w) (r : chosen e V P n k h G v) :
    w = v := by
  obtain ⟨i,x,hi,j₁,p,rfl⟩ := q
  obtain ⟨j,y,hj,j₂,r,rfl⟩ := r
  rcases a i j hi hj x y with l|l|l|⟨m,s,t,x₁,x₂,f,no⟩
  · exact l
  · exact (j₁ (u.grow _ _ _ b _ l)).elim
  · exact (j₂ (u.grow _ _ _ b _ l)).elim
  apply False.elim
  apply no
  intro i h
  exact (out_definite (x₁ i h) (p i (tll h f))).trans
    ((g i (tll h f)).trans (out_definite (r i (tll h f)) (x₂ i h)))

end CohenInternal
