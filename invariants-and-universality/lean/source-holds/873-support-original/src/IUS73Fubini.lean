import IUS73Sections
/-! A bad-section budget by adding the charges of disjoint fibres. -/
open IU16410 IU823FO IU881 IU821FO IU873 Classical
noncomputable section
namespace IU873Support
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 5600000
set_option maxRecDepth 5200
variable {Γ : Type u} {A : Ctx M Γ} {i j k : Γ → N M} {x y z : Γ → Real M}
variable {I a H : M.obj} {b : Real M}

def family (n : N M) (F : N M → Real M → Prop) : Cells M :=
  fun w m a => n ≤ m ∧ F w a

theorem together {F : N M → Real M → Prop} (n : N M) (d : ChoiceDef M F)
    (l : ∀ w, Local n (F w)) (u : ∀ a w v, F w a → F v a → w = v) :
    Coherent (family n F) :=
  ⟨fun w m a => ((Num.const n).le m).and (d w a),
    fun _ _ a b h t => ⟨t.1,l _ a b (h.mono t.1) t.2⟩,
    fun _ a w v t r => u a w v t.2 r.2⟩

theorem family_eq (n : N M) (F : N M → Real M → Prop) (w : N M) :
    family n F w n = F w := funext fun _ => propext (and_iff_right (refl n))

theorem heavy_count {E : Real M} {j k : N M} (u : Bound E (plus j k)) (n : N M) :
    stretch (size (heavy E (plus j k) k n) n) j ≤ pow n := by
  let b := plus j k
  let P := heavy E b k n
  let F := fun w x => w = Cyl x n ∧ P x
  let G := fibre E b n
  have d : Region M P := fun t => heavyD _ _ _ (Num.const _) t
  have f : ChoiceDef M F := fun w t => (w.eq (cylD t (Num.const _))).and (d t)
  have g : ChoiceDef M G := fibreD E b n
  have v := together (ev n) f
    (fun _ _ _ h t => ⟨t.1.trans (cyl_eq (h.mono (leP _ _))),
      heavyL _ _ _ _ _ _ (h.mono (leP _ _)) t.2⟩)
    (fun _ _ _ t r => t.1.trans r.1.symm)
  have w := together (ev n) g (fibreL E b n) (fun _ _ _ t r => t.1.trans r.1.symm)
  have bound (i : N M) : stretch (size (family (ev n) F i (ev n)) (ev n)) 0 ≤
      stretch (size (family (ev n) G i (ev n)) (ev n)) k := by
    rw [family_eq,family_eq,stretch_zero]
    by_cases p : ∃ a, F i a
    · obtain ⟨a,rfl,t⟩ := p
      have m : size (F (Cyl a n)) (ev n) ≤ size (windows M (Cyl a n) (ev n)) (ev n) := by
        apply size_mono (fun x => f (Num.const _) x)
          (fun x => inCylD x (Num.const _))
        intro z e
        change InCyl z (Cyl a n)
        rw [e.1];exact own _ _
      have z : lo (Cyl a n) = n := lo_tab _ _
      have l := window_size (m:=ev n) (w:=Cyl a n) (ll (.inl z) (leP _ _))
      rw [z,pow,ev,stretch_assoc] at l
      exact ll m (ll (cancel_stretch (.inl l)) (ll (.inr t) (stretch_mono _ (fibre_count E b n a))))
    rw [blank _ (fun x e => p ⟨x,e⟩)]
    exact zle _
  let r := IU873.Machine.limitWord n
  have q := batch_compare v w (ev n) 0 k bound r
  rw [stretch_zero] at q
  have l := size_mono d (batchR v.1 (ev n) r) (ev n) (fun x t =>
    ⟨Cyl x n,IU873.Machine.word_bound n x,refl _,rfl,t⟩)
  unfold ev at l
  rw [size_scale d (heavyL E b k n)] at l
  have z := size_mono (batchR w.1 (ev n) r) (stageR E b (ev n)) (ev n)
    (fun _ ⟨_,_,_,_,s⟩ => stage_mono (leP _ _) _ s)
  have h := stretch_mono j (ll l (ll q (stretch_mono k z)))
  rw [stretch_swap (size P n),stretch_swap (size (stage _ _ _) _),← stretch_assoc _ j k] at h
  apply cancel_stretch (n:=n)
  rw [show stretch (pow n) n = pow (ev n) by unfold pow ev;rw [stretch_assoc]]
  exact ll h ((bound_iff _ _).mp u (ev n))

theorem section_budget {P : Real M → Prop} {j k : N M} (e : Thin P (plus j k)) :
    Thin (fun x => ¬Thin (fun y => P (join x y)) k) j := by
  obtain ⟨E,u,f⟩ := e
  apply pack_thin (heavyD E (plus j k) k) (heavyL _ _ _)
    (fun l => heavy_mono _ _ _ l) (heavy_count u)
  intro x h
  apply byContradiction
  intro z
  apply h
  apply pack_thin (F:=fun n => sectionAt E (plus j k) n x)
    (fun n y => sectionD _ _ n (RV.const _) y) (fun _ => sectionL _ _ _ _)
    (fun l _ => stage_mono l _) (fun m => (total _ _).resolve_right (fun t => z ⟨m,t⟩))
  exact fun y t => (covered _ _ _).mp (f _ t)

theorem sections (ad : AD M) {P : Real M → Prop} (d : Region M P) (h : Fair M P) :
    Fair M (fun x => Fair M (fun y => P (join x y))) := by
  apply (fair_iff _).mpr
  intro j
  let F := fun k x => ¬Thin (fun y => ¬P (join x y)) k
  have f : ChoiceDef M F := by
    intro Δ A k x i v
    apply D.neg; apply D.exR
    let u := RV.view (V.last A)
    apply D.and (boundD u i.up)
    apply IU881.allR
    let y := RV.view (V.last A.up)
    exact (d (joinV v.up.up y)).neg.imp (openD u.up i.up.up y)
  apply (thin_sum (k:=j) ad f (fun k =>
    section_budget ((fair_iff _).mp h (plus (plus j (S k)) k)))).sub
  intro x t
  exact not_forall.mp (fun r => t ((fair_iff _).mpr r))

end IU873Support
