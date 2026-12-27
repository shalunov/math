import S223Split
open IU16410 IU823FO.Machine IU222FO IU223FO
open IU823FO hiding row
noncomputable section
namespace IU223FO.Slice
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 4500000
set_option maxRecDepth 6500
variable {Γ : Type u} {A : Ctx M Γ}
variable {I J F G i j k a Y W H r d U E K t v z : M.obj} {n m w b : N M}

theorem degree_count (x : Real M) : CountableIn M (degree x) := by
  obtain ⟨g,s,l⟩ := lower_list (d:=degree x) ⟨x,rfl⟩
  apply countable_range g
  intro z hz
  obtain ⟨y,rfl,_,w⟩ := (degree_spec _ _).mp hz
  obtain ⟨j,hj⟩ := (l y).mp ⟨x,rfl,w⟩
  exact ⟨j,seq_read s j hj⟩

theorem quotient (M : Model.{u}) :
    ∃ Z, IU221FO.Partition M Z ∧ ∀ d, M.mem d Z ↔ ∃ x : Real M, degree x = d := by
  obtain ⟨Z,t⟩ := sep (degreeSpace M) (p:=fun d => ∃ x : Real M, degree x = d) (by cp223)
  have e (d) : M.mem d Z ↔ ∃ x : Real M, degree x = d := by
    rw [t]
    exact ⟨And.right,fun ⟨x,r⟩ => ⟨r ▸ degree_bound x,_,r⟩⟩
  have mem (x : Real M) : M.mem x.v (degree x) :=
    (degree_spec x _).mpr ⟨_,rfl,TLe.refl _,TLe.refl _⟩
  refine ⟨Z,⟨?_,?_⟩,e⟩
  · intro C h
    obtain ⟨x,rfl⟩ := (e C).mp h
    exact ⟨⟨x,mem x⟩,(M.power_spec _ _).mp (degree_bound x),degree_count x⟩
  intro z
  refine ⟨degree z,(e _).mpr ⟨_,rfl⟩,mem z,?_⟩
  intro B h u
  obtain ⟨x,rfl⟩ := (e B).mp h
  obtain ⟨r,v,l⟩ := (degree_spec x _).mp u
  obtain rfl := Real.ext v
  exact (degree_eq _ _).mpr l

theorem total_graph {Z : M.obj}
    (e : ∀ d, M.mem d Z ↔ ∃ x : Real M, degree x = d) (y : OneOutput M I Y) :
    ∃ F, IU221FO.Into M I Z F ∧ ∀ b, DegreesAt M I b → read M F b = read M Y b := by
  obtain ⟨T,l⟩ := IU221FO.degree_domain M I
  let F := array M T (read M Y)
  have d : V (base M) (read M Y) := by fo
  have q (t) (h : DegreesAt M I t) : read M F t = read M Y t :=
    array_read (array_spec d) ((l t).mpr h)
  refine ⟨F,⟨?_,?_⟩,q⟩
  · intro z
    rw [canonical (J:=T) d]
    simp only [l,F]
  intro t ht
  rw [q t ht,e]
  exact y t ht

/-- Pull back the published conull finite-head conclusion to this exact
countable product. Both graphs are evaluated on the same raw rows. -/
theorem fair_restriction (ad : AD M) (c : CountableIn M I) (y : OneOutput M I Y)
    (a : M.obj) :
    ∃ F G, Head M I F ∧ OneOutput M F G ∧
      Typical M I (fun r => Output M I a Y r = Output M F a G r) := by
  obtain ⟨e,u⟩ := c
  obtain ⟨Z,p,q⟩ := quotient M
  obtain ⟨L,f,w⟩ := total_graph q y
  obtain ⟨F,G,v,k,g,E,s,b⟩ := IU221FO.fair_head ad u a p f
  refine ⟨F,G,⟨v,k⟩,fun t ht => (q _).mp (g.2 t ht),?_⟩
  let P := fun r => Output M I a Y r ≠ Output M F a G r
  have d : IU821FO.Region M (fun x => P (IU221FO.sample I e x)) := by
    intro Γ A x h
    have dx := IU221FO.sampleD h I e
    unfold P Output
    cp223
    all_goals exact dx
  apply (Dyadic.sample_null ad (P:=P) u d).mpr
  intro n
  refine ⟨E,s n,?_⟩
  intro x bad
  apply byContradiction
  intro t
  have z := b x (fun f => t (f n))
  dsimp only at z
  unfold IU221FO.cell IU221FO.degrees at z
  rw [w _ (draw_degrees _ _ _ _)] at z
  apply bad
  unfold Output
  rw [z]
  apply congrArg (read M G)
  apply draw_congr
  intro j hj
  rw [IU221FO.sample_at hj,IU221FO.sample_at (v j hj)]

end IU223FO.Slice
