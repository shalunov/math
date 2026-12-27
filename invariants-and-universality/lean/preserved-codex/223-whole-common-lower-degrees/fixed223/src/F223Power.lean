import F223Parseval
open IU16410 IU823FO.Machine IU222FO IU223FO
open IU823FO hiding row
noncomputable section
namespace IU223FO.Fixed
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 4500000
set_option maxRecDepth 6500
variable {Γ : Type u} {A : Ctx M Γ}
variable {I J F G i j k a Y W H r d U E K t v z : M.obj} {n m w b : N M}
open IU221FO IU223FO.Slice
variable {x y z₀ C₀ E₀ : Real M} {S₀ : M.obj}
open IU821FO IU222FO.Dyadic IU222FO.Decode IU222FO.CertifiedRecoding
variable {X Y' E' : N M → Prop} {i' j' a₀ b₀ l t₀ s : N M} {f g p q : Fn M}
variable {i₀ j₀ w₀ : N M} {P R : Real M → Prop}
variable {Z Z' : N M → Prop} {A₁ B₁ C₁ : N M → N M → Prop}

def coeff (n : N M) (X Y : N M → Prop) (i : N M) :=
  if lo i = 0 then coefficient n X (hi i) else coefficient n Y (hi i)

theorem coeff_in (n : N M) (d : finite X) (e : finite Y') : Inside (coeff n X Y') := by
  let i := Num.norm (V.root M)
  exact graph_exists (Num.cond (i.lo.eq (Num.const _))
    ((FnV.fixed (coefficient_in n d.1)).call i.hi)
    ((FnV.fixed (coefficient_in n e.1)).call i.hi))

theorem energy_bound (ad : AD M) (d : finite X) (e : finite Y')
    (x : ∀ i, X i → Level n i) (y : ∀ i, Y' i → Level n i) :
    energy n (coeff n X Y') ≤ stretch (plus (count X) (count Y')) n := by
  have a := coeff_in n d e
  have b := rect_card (modesD n) (modes_finite n) a a
  let f := fun i : N M => cp (lo (lo i)) (cp (hi (lo i)) (hi i))
  have t : Inside f := by
    let i := Num.norm (V.root M)
    exact graph_exists (i.lo.lo.cp (i.lo.hi.cp i.hi))
  have k := level_fin n
  have u := coefficient_in n d.1
  have v := coefficient_in n e.1
  rw [stretch_add,←parseval ad d x,←parseval ad e y]
  apply b.le (points_card (rect_card k.1 k.2 u u) (rect_card k.1 k.2 v v)) t
  · intro i h
    have w := h.2
    rcases h.1 with l|l
    · left
      simp only [endpoint,f,Rect,lo_cp,hi_cp]
      simp only [coeff,l.1,ite_true] at w
      exact ⟨l.1,l.2.1,w⟩
    right
    simp only [endpoint,f,Rect,lo_cp,hi_cp]
    simp only [coeff,l.1,ite_eq_right nz] at w
    exact ⟨l.1,l.2.1,w⟩
  intro i j _ _ h
  obtain ⟨r,s⟩ := cp_inj h
  obtain ⟨l,z⟩ := cp_inj s
  have y := (unpair _).symm.trans ((congr (congrArg cp r) l).trans (unpair _))
  exact (unpair _).symm.trans ((congr (congrArg cp y) z).trans (unpair _))

def work (n k : N M) (f : Fn M) := Rect (links n k) (f ∘ tag n) (f ∘ opposite n)
def workAt (n k : N M) (f : Fn M) (a i : N M) := work n k f i ∧ hi (hi (lo i)) = a

theorem work_fin (n k : N M) (v : Inside f) : finite (work n k f) :=
  let a := IU821FO.compose v (tag_inside n)
  let b := IU821FO.compose v (opposite_inside n)
  ⟨rectD (linksD _ _) a b,(rect_card (linksD _ _) (links_finite _ _) a b).bounded⟩

theorem workAtD (n k : N M) (v : Inside f) : SeqDef M (workAt n k f) :=
  fun a i => ((work_fin n k v).1 i).and (i.lo.hi.hi.eq a)

theorem section_fin {D : N M → Prop} (d : finite X) (z : LocalPred M D) (u : ∀ i, D i → X i) :
    finite D := by
  obtain ⟨k,w⟩ := d.2
  exact ⟨z,k,fun i h => w i (u i h)⟩

theorem workAt_fin (n k a : N M) (v : Inside f) : finite (workAt n k f a) :=
  section_fin (work_fin n k v) (fun i => workAtD n k v (Num.const a) i) (fun _ h => h.1)

theorem work_total (n k : N M) (v : Inside f) :
    IU821FO.Card (blocks (below k) (workAt n k f)) (products n k f) := by
  let i := Num.norm (V.root M)
  apply (finite_card (work_fin n k v)).map (f:=fun t => cp (hi (hi (lo t))) t)
    (graph_exists (i.lo.hi.hi.cp i)) (fun _ _ _ _ h => (cp_inj h).2)
  intro j
  constructor
  · exact fun h => ⟨_,h.2.1,by rw [h.2.2,unpair]⟩
  rintro ⟨t,u,rfl⟩
  simp only [blocks,workAt,lo_cp,hi_cp]
  exact ⟨u.1.2,u,trivial⟩

end IU223FO.Fixed
