import IU863Masks
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 5000000
set_option maxRecDepth 4800

open IU16410 IU823FO IU821FO Classical
noncomputable section
namespace IU863.Labels
universe u
variable {M : Model.{u}}
variable {Γ : Type u} {A : Ctx M Γ} {i j k : Γ → N M}
variable {x y z : Γ → Real M} {f g : Γ → M.obj}

namespace Masking
variable {T : Real M → Real M} {E U B : Real M} {k n : N M}

structure EvenPermutation (T : Real M → Real M) : Prop where
  internal : ∀ {Γ : Type u} {A : Ctx M Γ} {x : Γ → Real M}, RV A x → RV A (fun t => T (x t))
  inv : ∀ a, T (T a) = a
  stable : ∀ {a b : Real M} {n}, Agree a b (ev n) → Agree (T a) (T b) (ev n)

theorem flip_perm (M : Model.{u}) : EvenPermutation (M:=M) mask :=
  ⟨fun u => maskD u,mask_twice,fun p => mask_agree p⟩
theorem swap_perm (M : Model.{u}) : EvenPermutation (M:=M) swap :=
  ⟨fun u => swapD u,swap_twice,fun p => swap_agree p⟩

def cell (T : Real M → Real M) (k : N M) (w : N M) :=
  Cyl (T (unword w)) k

theorem EvenPermutation.cell_cyl (h : EvenPermutation T) (a : Real M) (n : N M) :
    cell T (ev n) (Cyl a (ev n)) = Cyl (T a) (ev n) :=
  (cyl_eq (h.stable (agreeCyl (unword_cyl (Cyl a (ev n)))))).symm

theorem EvenPermutation.count (h : EvenPermutation T)
    (l : ∀ a, stage B k (ev n) a → stage U k (ev n) (T a)) :
    charge B k (ev n) ≤ charge U k (ev n) := by
  have g : Inside (cell T (ev n)) :=
    graph_exists (cylD (h.internal (unwordD (Num.norm (V.root _)))) (Num.const _))
  apply (hit_count _ _ _).le (hit_count _ _ _) g
  · rintro _ ⟨a,rfl,b⟩
    exact ⟨T a,h.cell_cyl a n,l a b⟩
  rintro _ _ ⟨a,rfl,_⟩ ⟨b,rfl,_⟩ e
  have t := congrArg (cell T (ev n)) e
  simpa only [h.cell_cyl,h.inv] using t

theorem pull_back (h : EvenPermutation T) (u : Bound U k) :
    Thin (fun a => OpenAt U k (T a)) k := by
  let Q := fun w => ∀ a, InCyl a w → stage U k (lo w) (T a)
  let w := (Num.norm (V.root M)).hi
  let r := RV.view (V.last (base M))
  obtain ⟨B,g⟩ := mark_set (M:=M) (fun _ => Q) (by
    apply allR
    exact (inCylD r w.up).imp (stageD (RV.const _) (Num.const _) w.up.lo (h.internal r)))
  have m (l : N M) (a : Real M) (b : stage B k l a) : stage U k l (T a) := by
    obtain ⟨v,p,e,t⟩ := b
    exact stage_mono p _ ((g _ _).mp e a t)
  refine ⟨B,(bound_iff _ _).mpr (fun n => ?_),fun a p => ?_⟩
  · have v : stretch (charge B k n) n ≤ charge B k (ev n) := by
      change stretch (size (stage B k n) n) n ≤ size (stage B k (ev n)) (ev n)
      rw [← size_scale (stageR _ _ _) (stageL _ _ _)]
      exact size_mono (stageR _ _ _) (stageR _ _ _) _ (stage_mono (leP _ _))
    have b := h.count (n:=n) (m _)
    have q := ll (stretch_mono k (ll v b)) ((bound_iff U k).mp u (ev n))
    unfold ev pow at q
    rw [stretch_swap (charge _ _ _),stretch_assoc] at q
    exact cancel_stretch q
  obtain ⟨n,e⟩ := (covered _ _ _).mp p
  refine ⟨_,(g _ _).mpr ?_,own a (ev n)⟩
  intro b r
  rw [Cyl,lo_tab]
  exact stageL _ _ _ _ _ (h.stable (agreeCyl r)) (stage_mono (leP n n) _ e)

theorem thin_pull {P : Real M → Prop} (h : EvenPermutation T) (p : Thin P k) :
    Thin (fun a => P (T a)) k := by
  obtain ⟨U,t,v⟩ := p
  exact (pull_back h t).sub (fun a => v (T a))

/-- The two masked inputs and the interchange of halves are taken
on the same sample space. No conditional probability or external
Fubini theorem is used here. -/
def Four (U : Real M) (j : N M) (a : Real M) :=
  Prefix.Domain U j a ∧ Prefix.Domain U j (mask a) ∧
    Prefix.Domain U j (swap a) ∧ Prefix.Domain U j (mask (swap a))

theorem four_cost (h : Bound U (S (S k))) :
    Thin (fun a => ¬ Four U (S (S k)) a) k := by
  have p : Thin (OpenAt U (S (S k))) (S (S k)) := ⟨U,h,fun _ => id⟩
  have q := p.either (thin_pull (flip_perm M) p)
  apply (q.either (thin_pull (swap_perm M) q)).sub
  intro a u
  exact Classical.byContradiction (fun t =>
    u ⟨fun r => t (.inl (.inl r)),fun r => t (.inl (.inr r)),
       fun r => t (.inr (.inl r)),fun r => t (.inr (.inr r))⟩)

theorem avoids (U : Real M) (h : Bound U (S k)) :
    ∃ a, Prefix.Domain U (S k) a := by
  have e (n) : ∃ a, ¬stage U (S k) n a := by
    apply Classical.byContradiction; intro z
    have t : pow n ≤ charge U (S k) n := by
      apply (level_count n).subset (hit_count _ _ _)
      rintro _ ⟨a,rfl⟩
      exact ⟨a,rfl,not_not.mp (fun x => z ⟨a,x⟩)⟩
    have b := ll (stretch_mono (S k) t) ((bound_iff _ _).mp h n)
    rw [scaled_pow] at b
    have l : pow (S k) ≤ 1 := cancel_stretch b
    have p (j : N M) : 1 ≤ pow j := by
      apply D.ind (r:=fun j => 1 ≤ pow j) _ _ _ j
      · exact (Num.const _).le (stretchD (Num.const _) (Num.norm (V.root _)))
      · rw [pow,stretch_zero]; exact refl _
      intro i q
      rw [pow,stretch_s]; exact ll q (leP _ _)
    rw [pow,stretch_s] at l
    have y := ll (ll (monoL _ (p k)) (monoR _ (p k))) l
    rw [show (1 : N M) = S 0 from rfl,ps,p0] at y
    exact nlt y (next _)
  obtain ⟨a,r⟩ := Prefix.compact (F:=fun n a => ¬ stage U (S k) n a)
    (fun i x => (stageD (RV.const _) (Num.const _) i x).neg)
    (fun _ _ l a v t => v (stage_mono l a t)) e
  refine ⟨a,fun v => ?_⟩
  obtain ⟨n,z⟩ := (covered _ _ _).mp v
  obtain ⟨b,w,d⟩ := r n
  exact w (stageL _ _ _ _ _ d z)

theorem four_exists (v : Bound U (S (S (S k)))) :
    ∃ a, Four U (S (S (S k))) a := by
  obtain ⟨W,u,h⟩ := four_cost v
  obtain ⟨a,b⟩ := avoids W u
  exact ⟨a,not_not.mp (fun e => b (h a e))⟩
end Masking

end IU863.Labels
end
