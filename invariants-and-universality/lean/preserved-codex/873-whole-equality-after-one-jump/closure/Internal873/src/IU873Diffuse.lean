import IU873Support
/-! The empty support alternative is excluded here, directly on
the translated target. A fixed real computes a null set of reals. -/
open IU16410 IU823FO IU881 IU821FO Classical
noncomputable section
namespace IU873
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 1600000
set_option maxRecDepth 3800
variable {Γ : Type u} {A : Ctx M Γ} {i : Γ → N M} {x : Γ → Real M}

open IU873.Machine (padded paddedD padded_complete)
variable {I a H : M.obj} {b : Real M}

theorem point_thin (r : Real M) (k : N M) : Thin (fun z => z = r) k := by
  let w := Cyl r k
  let F := fun m a => lo w ≤ m ∧ InCyl a w
  have d : ChoiceDef M F := fun m a => ((Num.const _).le m).and (inCylD a (Num.const _))
  refine pack_thin d (fun _ _ _ h t => ⟨t.1,t.2.transfer (h.mono t.1)⟩)
    (fun l _ t => ⟨ll t.1 l,t.2⟩) ?_ ?_
  · intro m
    by_cases l : lo w ≤ m
    · have e : F m = windows M w m := funext fun _ => propext (and_iff_right l)
      have t := window_size l
      rw [show lo w = k from lo_tab _ _] at t
      rw [e,t]
      exact refl _
    rw [blank _ (fun _ h => l h.1),zero_stretch]
    exact zle _
  rintro _ rfl
  exact ⟨lo w,refl _,own _ _⟩

theorem lower_null (ad : AD M) (y : Real M) : Fair M (fun s => ¬TLe s y) := by
  let F := fun p (s : Real M) => ∀ i, padded y p i = bit s i
  have d : ChoiceDef M F := by
    intro Δ A i x p s
    apply D.allN
    let n := Num.norm (V.last A)
    exact (paddedD (RV.const y) p.up n).eq (bitD s.up n)
  apply (fair_iff _).mpr
  intro k
  apply (thin_sum (k:=k) ad d ?_).sub
  · intro s e
    exact padded_complete (not_not.mp e)
  intro p
  by_cases h : ∃ s, F p s
  · obtain ⟨s,t⟩ := h
    exact (point_thin s _).sub fun _ v => Real.by_bit fun i => (v i).symm.trans (t i)
  exact ((fair_iff _).mp (fair_true M) _).sub fun _ v => (h ⟨_,v⟩).elim

theorem diffuse (ad : AD M) (b y : Real M) :
    ¬ Fair M (fun s => degree (join b s) = degree y) := by
  intro v
  obtain ⟨s,h,t⟩ := fair_nonempty (fair_both v (lower_null ad y))
  exact t ((join_r _ _).trans ((degree_eq _ _).mp h).1)

theorem not_constant (ad : AD M) (h : ImageLaw I a H b) (y : Real M) :
    ¬ Fair M (fun z => output I a H z = degree y) := by
  let U := IU881.cut M (degrees M) (fun d => d = degree y)
  have t (x) : M.mem x U ↔ x = degree y :=
    (mem_cut _ ((V.root M).eq (V.const _)) _).trans
      ⟨And.right,fun e => ⟨e.symm ▸ in_degrees y,e⟩⟩
  have g : M.sub U (degrees M) := fun x u => ((t x).mp u).symm ▸ in_degrees y
  intro v
  exact diffuse ad b y (fair_mono ((((image_iff _ _ _ _).mp h).2 U g).mp
    (fair_mono v (fun _ => (t _).mpr))) fun _ => (t _).mp)

theorem nonempty_essential (ad : AD M) (h : ImageLaw I a H b) (d : Supported I a H) :
    ∃ i, M.mem i (essentials I a H) := by
  obtain ⟨T,t,u⟩ := d
  have f := ((mem_coins _ _ _).mp t).2
  obtain ⟨z,e⟩ := fair_nonempty f
  obtain ⟨y,r⟩ := (mem_degrees _).mp (output_mem (a:=a) h.1 z)
  apply byContradiction
  intro w
  apply not_constant ad h y
  exact fair_mono f (fun _ l => (u _ _ l e (fun i q => (w ⟨i,q⟩).elim)).trans r)

end IU873
