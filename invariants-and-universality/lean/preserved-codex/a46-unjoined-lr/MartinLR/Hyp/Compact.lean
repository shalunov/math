import MartinLR.Hyp.Order
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace MartinLR.Hyp
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
open Classical
set_option maxHeartbeats 3000000
set_option maxRecDepth 5500
variable {s f : Fn M} {x y b g r : Real M} {n m i j k e t u v w : N M}
variable {X Y : Γ → Real M} {I J K : Γ → N M} {F : Γ → Fn M}

theorem extendD (u : Num A I) (v : Num A J) : Num A (fun z => extend (I z) (J z)) :=
  u.lo.s.cp (v.cp u.hi)

theorem tab0 (u : Inside f) : tab 0 f = cp 0 0 := by
  unfold tab stack
  rw [iter_zero _ (show Step (fun i w => cp (f i) w) from
    fun a b => ((FnV.fixed u).call a).cp b)]

theorem tabS (u : Inside f) (i : N M) : tab (S i) f = extend (tab i f) (f i) := by
  simp only [tab,stack_s u,extend,lo_cp,hi_cp]

/-- Internal dependent iteration on words, choosing the least live child. -/
theorem branch {P : N M → Prop} (d : LocalPred M P) (start : P (cp 0 0))
    (step : ∀ f : Fn M, Inside f → ∀ n, P (tab n f) → ∃ i, P (extend (tab n f) i)) :
    ∃ f, Inside f ∧ ∀ n, P (tab n f) := by
  let pickChild := fun w => minim (fun i => P (extend w i))
  have c : ∀ {Γ : Type u} {A : Ctx M Γ} {I : Γ → N M}, Num A I →
      Num A (fun z => pickChild (I z)) := by
    intro Γ A I v
    exact minD (P:=fun z i => P (extend (I z) i)) (d (extendD v.up (Num.norm (V.last A))))
  let append := fun (_ w : N M) => extend w (pickChild w)
  have sd : Step append := fun _ a => extendD a (c a)
  let w := iter (cp 0 0) append
  have u : Inside w := graph_exists (Num.iter (s:=fun _ => append) (Num.const _)
    (Num.norm (V.root M)) (sd (Num.norm (V.last (base M))).up (Num.norm (V.last _))))
  let f := fun i => pickChild (w i)
  have a : Inside f := graph_exists (c ((FnV.fixed u).call (Num.norm (V.root M))))
  refine ⟨f,a,fun n => ?_⟩
  suffices h : tab n f = w n ∧ P (tab n f) from h.2
  apply D.ind (r:=fun i => tab i f = w i ∧ P (tab i f)) _ _ _ n
  · let i := Num.norm (V.root M)
    let t := i.tab (FnV.fixed a)
    exact (t.eq ((FnV.fixed u).call i)).and (d t)
  · rw [tab0 a,show w 0 = cp 0 0 from iter_zero _ sd]
    exact ⟨rfl,start⟩
  intro i ih
  have h := min_spec (P:=fun j => P (extend (tab i f) j))
    (fun k => d (extendD (Num.const _) k)) (step f a i ih.2)
  rw [tabS a,show w (S i) = append i (w i) from iter_succ _ sd _]
  change extend (tab i f) (pickChild (w i)) = extend (w i) (pickChild (w i)) ∧
    P (extend (tab i f) (pickChild (w i)))
  rw [← ih.1]
  exact ⟨rfl,h.1⟩

def SliceD (M : Model.{u}) (Q : Real M → N M → Prop) :=
  ∀ {Γ : Type u} {A : Ctx M Γ} {X : Γ → Real M} {I : Γ → N M},
    RV A X → Num A I → D A (fun z => Q (X z) (I z))

/-- Nested nonempty closed sections of the internal Cantor space intersect.
Closure is needed only at individual violated finite constraints. -/
theorem compact {Q : Real M → N M → Prop} (d : SliceD M Q)
    (mono : ∀ x i j, i ≤ j → Q x j → Q x i)
    (closed : ∀ x i, ¬Q x i → ∃ n, ∀ y, Agree x y n → ¬Q y i)
    (live : ∀ i, ∃ x, Q x i) : ∃ x, ∀ i, Q x i := by
  let P := fun w : N M => ∀ k, ∃ x, Cyl x (lo w) = w ∧ Q x k
  have h : LocalPred M P := by
    intro Γ A I w
    apply D.allN; apply D.exR
    let x := RV.view (V.last A.up)
    exact ((cylD x w.up.up.lo).eq w.up.up).and (d x (Num.norm (V.last A)).up)
  have z : P (cp 0 0) := by
    intro k
    obtain ⟨x,b⟩ := live k
    exact ⟨x,by rw [lo_cp,Cyl,tab0 (bitIn x)],b⟩
  have step : ∀ f : Fn M, Inside f → ∀ n, P (tab n f) → ∃ i, P (extend (tab n f) i) := by
    intro f _ n u
    by_cases g : P (extend (tab n f) 0)
    · exact ⟨0,g⟩
    refine ⟨1,fun k => ?_⟩
    obtain ⟨j,a⟩ := not_forall.mp g
    obtain ⟨x,e,b⟩ := u (plus j k)
    rw [lo_tab] at e
    have l : Cyl x (lo (extend (tab n f) (bit x n))) = extend (tab n f) (bit x n) := by
      rw [extend,lo_cp,lo_tab,cyl_extend,e,extend,lo_tab]
    have t : bit x n = 0 ∨ bit x n = 1 := by unfold bit; split <;> simp
    rcases t with t|t
    · rw [t] at l
      exact (a ⟨x,l,mono x _ _ (leP _ _) b⟩).elim
    rw [t] at l
    exact ⟨x,l,mono x _ _ (leQ _ _) b⟩
  obtain ⟨f,a,w⟩ := branch (P:=P) h z step
  refine ⟨tape f,fun i => Classical.byContradiction fun c => ?_⟩
  obtain ⟨n,p⟩ := closed _ _ c
  obtain ⟨x,e,b⟩ := w n i
  rw [lo_tab] at e
  apply p x _ b
  intro j t
  have eq := congrArg (fun v => look v j) e
  change look (tab n (bit x)) j = look (tab n f) j at eq
  rw [look_tab (bitIn x) t,look_tab a t] at eq
  rw [a.bit_tape,← eq,bit_bool]

end MartinLR.Hyp
