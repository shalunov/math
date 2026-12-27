import F223Correlation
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

theorem colored_inputs (n m : N M) (r : Region M R) (p : Region M P) :
    IU821FO.Card (blocks (below m) (fun a => Copies (hitAt n R P a) n))
      (stretch (count (Incident n m R P)) n) := by
  let f := fun i : N M => cp (hi (lo i)) (cp (lo (lo i)) (hi i))
  let i := Num.norm (V.root M)
  have t : Inside f := graph_exists (i.lo.hi.cp (i.lo.lo.cp i.hi))
  apply (copy_count (incidentD n m r p) (incident_card n m r p) n).map t
  · intro i j _ _ v
    obtain ⟨a,b⟩ := cp_inj v
    obtain ⟨c,d⟩ := cp_inj b
    have k := (unpair _).symm.trans ((congr (congrArg cp c) a).trans (unpair _))
    exact (unpair _).symm.trans ((congr (congrArg cp k) d).trans (unpair _))
  intro j
  constructor
  · intro h
    obtain ⟨_,⟨a,b⟩,v⟩ := unpack h.2
    refine ⟨cp (cp (lo (hi j)) (lo j)) (hi (hi j)),
      ⟨_,_,rfl,?_,v⟩,by simp only [f,lo_cp,hi_cp,unpair]⟩
    simp only [Incident,lo_cp,hi_cp]
    exact ⟨a,h.1,b⟩
  rintro ⟨_,⟨k,u,rfl,⟨a,e,b⟩,v⟩,rfl⟩
  simp only [f,blocks,lo_cp,hi_cp]
  exact ⟨e,_,_,rfl,⟨a,b⟩,v⟩

theorem colored_sum (ad : AD M) (r : Region M R) (p : Region M P) (d : Local n P)
    (z : ∀ a, a < m → Local n (fun y => P (motion a y))) :
    stretch (count (Incident n m R P)) n ≤ plus (area m (area (size P n) (size R n)))
      (products n m (coeff n (slice P n) (slice R n))) := by
  have a := coeff_in n (cube_fin p n) (cube_fin r n)
  let v := grid (slice P n) (slice R n)
  have y : LocalPred M v := (grid_fin (cube_fin p n) (cube_fin r n)).1
  have t : SeqDef M (fun _ : N M => v) := fun _ i => y i
  have k := grid_card (size_card p n) (size_card r n)
  have u : IU821FO.Card (blocks (below m) (fun _ => v))
      (area m (area (size P n) (size R n))) := grid_card (range_card _) k
  apply blocks_le ad (below_fin m).1 (fibresD (P:=hitAt n R P) (hitAtD n r p) n)
    (mergeD t (workAtD n m a)) (colored_inputs n m r p)
    (blocks_add u (work_total n m a))
  intro i h
  exact (embeds_iff (copy_count (fun j => hitAtD n r p (Num.const i) j)
    (hitAt_card n i r p) n)
    (points_card k (finite_card (workAt_fin n m i a)))).mpr (correlation ad r p d (z i h) h)

theorem constant_term (h : stretch m (three M) ≤ pow n) (l : N M) :
    area (colors (three M)) (area m l) ≤ stretch (stretch l (three M)) n := by
  have z : colors (three M) = pow (plus (three M) (three M)) := by
    unfold colors
    rw [show plus (three M) (three M) = S (S (S (three M))) by
      unfold three; rw [ps,ps,show (1:N M) = S 0 from rfl,ps,p0]]
    rw [pow,pow,stretch_s 1 (S (S (three M)))]
    rfl
  have t := stretch_mono (three M) (area_mono l h)
  rw [area_stretch,area_swap (pow n),area_pow,stretch_swap l] at t
  rw [z,area_swap,area_pow,stretch_assoc]
  exact t

theorem cut_of_ad (M : Model.{u}) (ad : AD M) : CutBound (three M) := by
  intro n P R p d b r _ z
  have u := coeff_in n (cube_fin p n) (cube_fin r n)
  have v := energy_bound ad (n:=n) (cube_fin p n) (cube_fin r n)
    (fun _ => hitLevel) (fun _ => hitLevel)
  have a := ll (sixty_four ad n u) (stretch_mono _ v)
  have k := ll (colored_sum ad r p d z) (sum_mono (constant_term b (size R n)) a)
  change stretch _ n ≤ plus (stretch (stretch (size R n) (three M)) n)
    (stretch (stretch (plus (size P n) (size R n)) n) (three M)) at k
  rw [stretch_swap (plus _ _),←stretch_add,stretch_add (size P n),
    IU823FO.comm (stretch (size P n) _),←add_assoc,←stretch_s] at k
  exact cancel_stretch k

theorem prediction_impossible (ad : AD M) (o : Obstruction x 1 G C₀ E₀) :
    ¬Eventual G 1 := fun t => cut_forbidden ad o t (cut_of_ad M ad)

end IU223FO.Fixed
