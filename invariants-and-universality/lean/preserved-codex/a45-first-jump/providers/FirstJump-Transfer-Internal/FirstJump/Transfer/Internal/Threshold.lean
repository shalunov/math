import FirstJump.Transfer.Internal.Effective
import FirstJump.Transfer.Internal.Arithmetic
import RR.ModelCover

/-! Positive dyadic mass comparisons on clopen windows of the actual model.
All thresholds are strict. A single extra power of two absorbs the internal
open cover of the exceptional set. -/
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace FirstJump.Transfer.Internal
universe u
variable {M : Model.{u}}
open Classical Computes
set_option maxHeartbeats 3700000
set_option maxRecDepth 5000
variable {j k m n p t w : N M} {U V y : Real M} {A B : Real M → Prop}
  {F G : N M → Real M → Prop}

def Above (U : Real M) (j : N M) (A : Real M → Prop) (p w : N M) :=
  ∃ n, p ≤ n ∧ stretch w n < stretch (size (fun x => stage U j n x ∧ A x) n) (S p)

def ModNull (U V : Real M) (j : N M) :=
  ∀ k, Thin (fun x => OpenAt U j x ∧ ¬ OpenAt V j x) k

theorem compact_inside (r : Region M A) (l : Local m A)
    (d : ChoiceDef M F) (s : ∀ n, Local n (F n))
    (e : ∀ i j, i ≤ j → ∀ x, F i x → F j x)
    (h : ∀ x, A x → ∃ n, F n x) : ∃ n, ∀ x, A x → F (plus m n) x := by
  let H := fun n x => m ≤ n ∧ (A x → F n x)
  have q : ChoiceDef M H := fun i x => ((Num.const _).le i).and ((r x).imp (d i x))
  have v (n) : Local n (H n) := fun x y a u => ⟨u.1,fun t =>
    s _ _ _ a (u.2 ((l.upward u.1) _ _ (fun i z => (a i z).symm) t))⟩
  have c (x) : ∃ n, H n x := by
    by_cases z : A x
    · obtain ⟨n,g⟩ := h x z
      exact ⟨plus m n,leP _ _,fun _ => e _ _ (leQ _ _) _ g⟩
    exact ⟨m,refl _,fun p => (z p).elim⟩
  obtain ⟨n,g⟩ := RR.Internal.bounded_stage q v
    (fun _ _ f x a => ⟨ll a.1 f,fun b => e _ _ f x (a.2 b)⟩) c
  exact ⟨n,fun x p => e _ _ (leQ _ _) _ ((g x).2 p)⟩

theorem size_split (r : Region M A) (d : Region M B) {C : Real M → Prop}
    (u : Region M C) (z : ∀ x, A x → B x ∨ C x) (n : N M) :
    size A n ≤ plus (size B n) (size C n) := by
  apply union_count (size_card r n) (size_card d n) (size_card u n)
    (slice_local d n) (slice_local u n)
  rintro _ ⟨x,rfl,p⟩
  exact (z _ p).imp (fun q => ⟨x,rfl,q⟩) (fun q => ⟨x,rfl,q⟩)

theorem strict_later {a b : N M} (h : stretch w m < stretch a p)
    (u : stretch a n ≤ b) : stretch w (plus m n) < stretch b p := by
  rw [stretch_assoc]
  have c := stretch_lt n h
  rw [stretch_swap a] at c
  exact tll c (stretch_mono p u)

/-- A positive strict comparison at depth m has a gap of at least one
unit at that depth. Pass to any later depth and subtract the error cover. -/
theorem strict_error {a b c : N M} (h : stretch w m < stretch a p)
    (u : stretch a n ≤ plus b c)
    (v : stretch c (S (plus p m)) ≤ pow (plus m n)) :
    stretch w (plus m n) < stretch b p := by
  have g : stretch c p < pow n := by
    rw [stretch_s,stretch_assoc,pow,comm m n,stretch_assoc] at v
    have z := pow_pos (plus m n)
    have g' : stretch (stretch c p) m < stretch (pow n) m := by
      rw [pow,comm m n,stretch_assoc] at z
      simp only [plus_eq] at v
      unfold pow
      grind
    exact (total _ _).resolve_left (fun u => nlt (stretch_mono m u) g')
  have t := stretch_mono n (Sle.mpr h)
  have a1 : S (stretch w m) = plus (stretch w m) 1 := by rw [show (1:N M) = S 0 from rfl,ps,p0]
  rw [a1,stretch_add,stretch_swap a] at t
  have s := ll t (stretch_mono p u)
  rw [stretch_add] at s
  unfold pow at g
  rw [stretch_assoc]
  simp only [plus_eq] at s
  grind

theorem above_mono (r : Region M A) (l : Local p A)
    (e : ModNull U V j) (h : Above U j A p w) : Above V j A p w := by
  obtain ⟨m,b,c⟩ := h
  let k := S (plus (S p) m)
  obtain ⟨W,u,g⟩ := e k
  let Z := fun x => stage U j m x ∧ A x
  have a : Region M Z := fun x => (stageR _ _ _ x).and (r x)
  have t : Local m Z := fun _ _ q h => ⟨stageL _ _ _ _ _ q h.1,l.upward b _ _ q h.2⟩
  let F := fun n x => stage V j n x ∨ stage W k n x
  have d : ChoiceDef M F := fun i x => (stageD (RV.const _) (Num.const _) i x).or
    (stageD (RV.const _) (Num.const _) i x)
  have s (n) : Local n (F n) := fun _ _ h p => p.imp
    (stageL _ _ _ _ _ h) (stageL _ _ _ _ _ h)
  have f (x) (v : Z x) : ∃ n, F n x := by
    by_cases q : OpenAt V j x
    · obtain ⟨n,l⟩ := (covered _ _ _).mp q
      exact ⟨n,.inl l⟩
    obtain ⟨n,l⟩ := (covered _ _ _).mp (g x ⟨stage_open x v.1,q⟩)
    exact ⟨n,.inr l⟩
  obtain ⟨n,z⟩ := compact_inside a t d s
    (fun _ _ y x h => h.imp (stage_mono y x) (stage_mono y x)) f
  refine ⟨plus m n,ll b (leP _ _),strict_error c ?_ ((bound_iff _ _).mp u (plus m n))⟩
  rw [← size_scale a t]
  exact size_split a (B:=fun x => stage V j (plus m n) x ∧ A x)
    (fun x => (stageR _ _ _ x).and (r x)) (stageR W k (plus m n))
    (fun x q => (z x q).imp_left (fun y => ⟨y,q.2⟩)) _

/-- The strict mass test is equivalent to one using the actual program's
finite, positively witnessed outputs. -/
theorem above_iff {e : N M} (r : Region M A) (l : Local p A)
    (g : ∀ j x, OpenAt U j x ↔ ∃ n, Oracle.Seen y e j n x) :
    Above U j A p w ↔
      ∃ n, p ≤ n ∧ stretch w n < stretch (size (cells y e j n A) n) (S p) := by
  constructor
  · rintro ⟨m,b,c⟩
    let Z := fun x => stage U j m x ∧ A x
    have a : Region M Z := fun x => (stageR _ _ _ x).and (r x)
    have t : Local m Z := fun _ _ q h => ⟨stageL _ _ _ _ _ q h.1,l.upward b _ _ q h.2⟩
    obtain ⟨n,z⟩ := compact_inside a t (F:=Oracle.Seen y e j)
      (fun i x => Oracle.seenD _ (Num.const _) (Num.const _) i x) (Oracle.seenL _ _ _)
      (fun _ _ h _ => Oracle.seen_mono h) (fun x q => (g j x).mp (stage_open x q.1))
    refine ⟨_,ll b (leP m n),strict_later c ?_⟩
    rw [← size_scale a t]
    exact size_mono a (Q:=cells y e j (plus m n) A)
      (fun x => (Oracle.seenR _ _ _ _ x).and (r x)) _ (fun x v => ⟨z x v,v.2⟩)
  rintro ⟨m,b,c⟩
  have a : Region M (cells y e j m A) := fun x => (Oracle.seenR _ _ _ _ x).and (r x)
  have t : Local m (cells y e j m A) := fun _ _ q h =>
    ⟨Oracle.seenL _ _ _ _ _ _ q h.1,l.upward b _ _ q h.2⟩
  obtain ⟨n,z⟩ := compact_inside a t (F:=stage U j)
    (fun i x => stageD (RV.const _) (Num.const _) i x) (stageL _ _)
    (fun _ _ h => stage_mono h) (fun x q => (covered _ _ _).mp ((g j x).mpr ⟨_,q.1⟩))
  refine ⟨_,ll b (leP m n),strict_later c ?_⟩
  rw [← size_scale a t]
  exact size_mono a (Q:=fun x => stage U j (plus m n) x ∧ A x)
    (fun x => (stageR _ _ _ x).and (r x)) _ (fun x v => ⟨z x v,v.2⟩)

end FirstJump.Transfer.Internal
