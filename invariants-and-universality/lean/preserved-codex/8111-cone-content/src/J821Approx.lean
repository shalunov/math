import J821Slices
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

variable {m n r : N M} {B : Real M}
theorem apart (e : m ≤ n) : ∃ b, n = plus m b := by
  have l : n < plus m (S n) := by rw [ps]; exact ltS.mpr (leQ _ _)
  obtain ⟨b,_,q⟩ := (split_sum m (S n) n l).resolve_left (nlt e)
  exact ⟨b,q⟩
theorem stretch_swap (a b c : N M) :
    stretch (stretch a b) c = stretch (stretch a c) b := by
  rw [← stretch_assoc,comm b c,stretch_assoc]
theorem drop_add {a b c : N M} (e : plus a b ≤ plus a c) : b ≤ c :=
  (total b c).resolve_right fun u => nlt e (strictR _ u)
theorem scaled_pow (a b : N M) : stretch (pow a) b = stretch (pow b) a :=
  stretch_swap 1 a b

def Reaches (B : Real M) (j k b n : N M) :=
  stretch b n ≤ stretch (charge B j n) k
theorem reachesD {l : Γ → N M} (a : RV A x) (b : Num A i) (c : Num A j)
    (d : Num A k) (e : Num A l) :
    D A (fun t => Reaches (x t) (i t) (j t) (k t) (l t)) :=
  (stretchD d e).le (stretchD (chargeD a b e) c)

theorem reaches_le {j k b : N M} (h : Reaches B j k b n) : b ≤ pow k := by
  have a := ll h (stretch_mono k (charge_le B j n))
  rw [scaled_pow] at a
  exact cancel_stretch a

theorem reaches_later {j k b : N M} (h : Reaches B j k b m) (l : m ≤ n) :
    Reaches B j k b n := by
  obtain ⟨t,rfl⟩ := apart l
  have e : stretch (charge B j m) t ≤ charge B j (plus m t) := by
    change stretch (size (stage B j m) m) t ≤ size (stage B j (plus m t)) (plus m t)
    rw [← size_scale (stageR _ _ _) (stageL _ _ _)]
    exact size_mono (stageR _ _ _) (stageR _ _ _) _ (stage_mono l)
  unfold Reaches
  rw [stretch_assoc]
  have u := stretch_mono t h
  rw [stretch_swap (charge _ _ _)] at u
  exact ll u (stretch_mono _ e)

theorem max_index {P : N M → Prop} (p : LocalPred M P) (h : P 0) (b : Bounded P) :
    ∃ i, P i ∧ ¬P (S i) := by
  obtain ⟨k,l⟩ := b
  obtain ⟨j,r⟩ := Machine.least (P:=fun i => ¬P i)
    (p (Num.norm (V.root M))).neg ⟨k,fun a => ir _ (l _ a)⟩
  rcases casesN j with rfl|⟨i,rfl⟩
  · exact (r.1 h).elim
  exact ⟨i,not_not.mp (r.2 i (next _)),r.1⟩

def NearStage (B : Real M) (j k n : N M) :=
  ∃ b, Reaches B j k b n ∧ ¬ ∃ i, Reaches B j k (S b) i
theorem nearD {l : Γ → N M} (a : RV A x) (b : Num A i) (c : Num A j)
    (e : Num A l) : D A (fun t => NearStage (x t) (i t) (j t) (l t)) := by
  apply D.exN
  let u := Num.norm (V.last A)
  apply D.and (reachesD a.up b.up c.up u e.up)
  apply D.neg; apply D.exN
  exact reachesD a.up.up b.up.up c.up.up u.s.up (Num.norm (V.last _))
theorem near_stage (B : Real M) (j k : N M) : ∃ m, NearStage B j k m := by
  let P := fun b => ∃ n, Reaches B j k b n
  have d : LocalPred M P := by
    intro Γ A i u
    apply D.exN
    exact reachesD (RV.const _) (Num.const _) (Num.const _) u.up (Num.norm (V.last _))
  have a : P 0 := ⟨0,by unfold Reaches; rw [zero_stretch]; exact zle _⟩
  obtain ⟨b,⟨n,e⟩,r⟩ := max_index d a ⟨S (pow k),fun _ ⟨_,t⟩ => ltS.mpr (reaches_le t)⟩
  exact ⟨n,b,e,r⟩

def Tail (B : Real M) (j m n : N M) (a : Real M) :=
  stage B j n a ∧ ¬stage B j m a
theorem tailR (B : Real M) (j m n : N M) : Region M (Tail B j m n) :=
  fun t => ((stageR B j n) t).and ((stageR B j m) t).neg
theorem tailL (B : Real M) (j : N M) (l : m ≤ n) : Local n (Tail B j m n) :=
  fun a b e t => ⟨stageL _ _ _ a b e t.1,
    fun r => t.2 (stageL _ _ _ b a (fun i h => (e.mono l i h).symm) r)⟩

theorem reach_gap {a b k : N M} (u : stretch b n ≤ stretch m k)
    (l : ¬ stretch (S b) n ≤ stretch (plus m a) k) :
    stretch a k ≤ pow n := by
  apply drop_add (a:=stretch b n)
  have r := (total (stretch (S b) n) (stretch (plus m a) k)).resolve_left l
  rw [show S b = plus b 1 from by rw [show (1:N M) = S 0 from rfl,ps,p0],
    stretch_add,stretch_add] at r
  exact ll (monoL _ u) (.inr r)

theorem near_tail {j k : N M} (h : NearStage B j k m) (l : m ≤ n) :
    stretch (size (Tail B j m n) n) k ≤ pow n := by
  obtain ⟨b,u,t⟩ := h
  have q : stretch b n ≤ stretch (size (stage B j m) n) k := by
    obtain ⟨e,rfl⟩ := apart l
    rw [size_scale (stageR _ _ _) (stageL _ _ _),stretch_swap,stretch_assoc]
    exact stretch_mono e u
  have r : charge B j n = plus (size (stage B j m) n) (size (Tail B j m n) n) := by
    apply size_add (T:=stage B j n) (stageR _ _ _) (tailR _ _ _ _)
      ((stageL _ _ _).upward l) (fun _ x y => y.2 x)
    intro a
    exact ⟨fun v => if r : stage B j m a then .inl r else .inr ⟨v,r⟩,
      fun v => v.elim (stage_mono l a) And.left⟩
  exact reach_gap q (fun p => t ⟨n,by unfold Reaches; rw [r]; exact p⟩)

end IU821FO

