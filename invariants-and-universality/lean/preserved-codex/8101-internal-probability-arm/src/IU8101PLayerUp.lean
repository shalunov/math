import IU8101PLayer
open IU16410 IU823FO IU8111 Classical
open IU862.Native.Arithmetic IU862.Native.Iteration IU862.Native.Iteration.Raw
open IU862.Native.Bridge
noncomputable section
namespace IU8101.FO.Probability
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
set_option maxHeartbeats 4200000
set_option maxRecDepth 6100

variable {X Dm C R I J μ ν ξ ζ G E : M.obj}

theorem layer_up (ad : AD M) (p : Codes M X Dm C R)
    (s : Supplied M X Dm μ) (a : Split M I J) (m : ProductLaw M X Dm μ M.omega ν)
    (h : ProductLaw M X Dm μ I ξ) (t : ProductLaw M X Dm μ J ζ)
    (g : ∀ i : N M, Event (piChart M X Dm M.omega) (read M G i.v))
    (e : Event (piChart M X Dm M.omega) E) (j : UpLimit M G E)
    (k : ∀ i : N M, LayerBound M X Dm I J ν ξ ζ (read M G i.v)) :
    LayerBound M X Dm I J ν ξ ζ E := by
  intro B b c r l z hz
  have u := h.1.cuts _ b
  have w := qCode_read (((numerical_cut_spec _).mp (cutMul_mem u r)).1 _ hz)
  have d : cutHas (CutMul M (read M ξ B) c) (qRead M z) := by rwa [cutHas,w]
  obtain ⟨v,q,hv,hq,lt⟩ := (cutMul_has u r _).mp d
  obtain ⟨q',hp,qq⟩ := numerical_cut_round r hq
  let H := tab M M.omega fun i => layer M X I J ζ B (read M G i) (qCode q')
  have f (i : N M) : read M H i.v = layer M X I J ζ B (read M G i.v) (qCode q') := by
    have y : V (base M) (fun i => layer M X I J ζ B (read M G i) (qCode q')) := by
      apply vPart (V.const _)
      exact (V.const _).mem (vMass _ _ _ _ ((V.const G).rd (V.root M).up.up) (V.last _))
    exact (tab_spec M.omega y).2 _ i.ok
  have bt (i : N M) : Event (piChart M X Dm I) (read M H i.v) := by
    rw [f]
    exact layer_event p a t.1 (g i) b (cp q'.num q'.den)
  have sH : UpLimit M H B := by
    constructor
    · intro i i' y x
      rw [f,f,layer_spec,layer_spec]
      intro v'
      refine ⟨v'.1,?_⟩
      apply pi_mono p (tail_sub a) t.1 (section_event p a (g i) (b.1 _ v'.1))
        (section_event p a (g i') (b.1 _ v'.1)) _ _ v'.2
      intro x'
      rw [section_spec,section_spec]
      exact fun o => ⟨o.1,j.1 i i' y _ o.2⟩
    intro x
    simp only [f,layer_spec]
    constructor
    · intro hx
      obtain ⟨i,y⟩ := (mass_up ad p s a t g e j (b.1 _ hx) _).mp (l x hx _ hp)
      exact ⟨i,hx,y⟩
    exact fun ⟨_,y,_⟩ => y
  obtain ⟨i,hi⟩ := ((pi_limits ad p s a.1 h bt b).1 sH _).mp hv
  have qb := rationalCut_mem q'
  have o := k i (read M H i.v) (bt i) _ qb (by
    intro x hx y hy
    rw [f,layer_spec] at hx
    obtain ⟨j',l'⟩ := (rationalCut_spec _ _).mp hy
    have y' := numerical_cut_down (mass_bounds p a t.1 (g i) ⟨x,b.1 _ hx.1⟩).1 hx.2 l'
    rwa [cutHas,qCode_read j'] at y')
  have y := (cutMul_has (h.1.cuts _ (bt i)) qb (qRead M z)).mpr
    ⟨v,q,hi,(rationalCut_has _ _).mpr qq,lt⟩
  rw [cutHas,w] at y
  apply pi_mono p (fun _ y => y) m.1 (portion_event a.1 (bt i) (g i)) (portion_event a.1 b e) _ z (o _ y)
  intro x
  rw [portion_spec,portion_spec,f,layer_spec,j.2]
  exact fun l' => ⟨⟨l'.1.1,l'.1.2.1⟩,i,l'.2⟩

end IU8101.FO.Probability
