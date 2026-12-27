import IU863Kraft
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option maxRecDepth 4200
open IU16410 IU823FO IU821FO Classical
noncomputable section
namespace IU863
universe u
variable {M : Model.{u}}
variable {Γ : Type u} {A : Ctx M Γ} {i j : Γ → N M}

namespace Kraft

def Record (w : Fn M) (L i : N M) := slice (cell (w i)) L

variable {w : Fn M} {L n k m : N M}

theorem recordD (hw : Inside w) (L : N M) : SeqDef M (Record w L) := by
  intro Γ A i j u v
  apply D.exR
  let r := RV.view (V.last A)
  exact (v.up.eq (cylD r (Num.const _))).and (inCylD r ((FnV.fixed hw).call u.up))

theorem record_sub (w : Fn M) (L i t : N M) (u : Record w L i t) : Level L t := by
  obtain ⟨r,e,_⟩ := u; exact ⟨r,e⟩

theorem record_bound (hw : Inside w) (k : N M) (fits : ∀ i, i < m → lo (w i) ≤ L) :
    stretch (count (Rows (Record w L) m)) k ≤ cost (fun i => lo (w i)) k m L := by
  have l : Inside (fun i => lo (w i)) := by
    apply graph_exists; exact ((FnV.fixed hw).call (Num.norm (V.root M))).lo
  have d : SeqDef M (Record w L) := recordD hw L
  apply D.ind (r:=fun m => (∀ i, i < m → lo (w i) ≤ L) →
    stretch (count (Rows (Record w L) m)) k ≤ cost (fun i => lo (w i)) k m L) _ _ _ m fits
  · apply D.imp
    · obtain ⟨_,e⟩ := hw.repr; rw [e]; fd
    apply Num.le (stretchD (SeqDef.size (F:=Rows (Record w L)) d.rows
        (Num.norm (V.root M))) (Num.const _))
    obtain ⟨_,e⟩ := hw.repr; rw [e]; unfold cost pow2; fx
  · intro _; rw [no_rows,zero_stretch]; exact zle _
  intro i ih f
  rw [cost_step l]
  apply ll (stretch_mono k (rows_s d (record_sub w L) i))
  rw [stretch_add]
  exact sum_mono (ih (fun j hj => f j (trans hj (next i))))
    (.inl (charge_cell (f i (next i)) k))

theorem bank (hw : Inside w) :
    ∃ E : Real M, ∀ j t, Mark E j t ↔ ∃ i, t = w i := by
  obtain ⟨_,e⟩ := hw.repr
  apply mark_set (fun _ t => ∃ i, t = w i)
  rw [e]; fd

theorem bank_bound (hw : Inside w) {E : Real M}
    (e : ∀ j t, Mark E j t ↔ ∃ i, t = w i)
    (b : ∀ m L, (∀ i, i < m → lo (w i) ≤ L) →
      cost (fun i => lo (w i)) k m L ≤ pow2 L) : Bound E k := by
  apply (bound_iff _ _).mpr
  intro n
  let F := fun i t => lo (w i) ≤ n ∧ Record w n i t
  have d : SeqDef M F := fun i t =>
    ((((FnV.fixed hw).call i).lo.le (Num.const n))).and (recordD hw n i t)
  obtain ⟨m,h⟩ := cover_bound (hit_pred E k n) (hit_count E k n).bounded d (by
    rintro _ ⟨a,rfl,q,len,t,v⟩
    obtain ⟨i,rfl⟩ := (e _ _).mp t
    exact ⟨i,len,a,rfl,v⟩)
  have l : Inside (fun i => lo (w i)) := by
    apply graph_exists; exact ((FnV.fixed hw).call (Num.norm (V.root M))).lo
  obtain ⟨p,u⟩ := finite_bound l m
  let L := plus n p
  have f (i) (hi : i < m) : lo (w i) ≤ L := ll (u i hi) (leQ n p)
  have cmp : size (stage E k n) L ≤ count (Rows (Record w L) m) := by
    apply (size_card (stageR _ _ _) _).subset (rows_card (recordD hw L) (record_sub w L) _)
    rintro _ ⟨a,rfl,t⟩
    obtain ⟨i,hi,fit,s,r,v⟩ := h (Cyl a n) ⟨a,rfl,t⟩
    exact ⟨i,hi,a,rfl,InCyl.transfer v ((agreeCyl (a:=s) (b:=a) (n:=n) (by rw [← r]; exact own _ _)).mono fit)⟩
  have t := ll (stretch_mono k cmp) (ll (record_bound hw k f) (b _ _ f))
  unfold L at t
  rw [size_scale (stageR E k n) (stageL _ _ _) p,stretch_swap] at t
  apply cancel_stretch (n:=p)
  change stretch (stretch (size (stage E k n) n) k) p ≤ stretch (pow n) p
  rw [pow,← stretch_assoc 1 n p]
  exact t

end Kraft

theorem ae_iff_thin (P : Real M → Prop) : AE P ↔ ∀ k, Thin (fun r => ¬ P r) k := by
  refine ⟨?_,Kraft.thin_ae⟩
  intro h k
  obtain ⟨l,b,hl,hb,q,t⟩ := h k
  let w := fun i => tab (l i) (fun j => b (cp i j))
  have hw : Inside w := by
    apply graph_exists
    unfold w
    apply Num.tab
    · exact (FnV.fixed hl).call (Num.norm (V.root M))
    · exact (FnV.fixed hb).call
        ((Num.norm (V.root M)).up.cp (Num.norm (V.last _)))
  obtain ⟨E,e⟩ := Kraft.bank hw
  have u : (fun i => lo (w i)) = l := funext fun _ => lo_tab _ _
  refine ⟨E,Kraft.bank_bound hw e (by rw [u]; intro m L f; apply q; simpa only [w,lo_tab] using f),fun r hr => ?_⟩
  obtain ⟨i,v⟩ := t r hr
  refine ⟨w i,(e _ _).mpr ⟨i,rfl⟩,fun j hj => ?_⟩
  have f : Inside (fun j => b (cp i j)) :=
    graph_exists ((FnV.fixed hb).call ((Num.const _).cp (Num.norm (V.root M))))
  unfold w at hj ⊢
  rw [lo_tab] at hj
  rw [look_tab f hj]; exact v j hj

theorem AE.both {P Q : Real M → Prop} (u : AE P) (v : AE Q) :
    AE (fun a => P a ∧ Q a) := by
  apply Kraft.thin_ae
  intro k
  apply (((ae_iff_thin _).mp u (S k)).either ((ae_iff_thin _).mp v (S k))).sub
  intro r h
  by_cases p : P r
  · exact .inr fun q => h ⟨p,q⟩
  · exact .inl p


end IU863
end
