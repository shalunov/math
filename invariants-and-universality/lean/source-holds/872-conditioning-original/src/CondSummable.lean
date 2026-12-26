import CondSeries

namespace IU872.ZF.ZFAD
universe u
open Ops.Model
variable {V : Type u} {E : V → V → Prop} (z : ZFAD E)
set_option maxHeartbeats 6000000

theorem coherent_grid {F W : V} (f : z.model.TapeLusin W F) (L : V) :
    ∃ R K, z.model.CForecast F W L R K ∧ z.model.CCoherent R := by
  let h := z.model
  obtain ⟨P,e⟩ := h.cc_complement W L
  obtain ⟨T,l⟩ := h.cc_chart z.comparison_ready f L
  obtain ⟨U,r⟩ := h.cc_chart z.comparison_ready f P
  obtain ⟨K,kw,full,clean⟩ := z.cc_full_set f e l r
  obtain ⟨R,s⟩ := h.cc_score W T
  refine ⟨R,K,⟨s.1,kw,full,fun _ hm t _ hx => h.cc_grid s hm t hx,
    fun _ hm => h.cc_band f l s hm,?_,?_⟩,h.cc_coherent z.comparison_ready f.sub l s⟩
  · exact fun _ _ hm d _ _ _ eq _ c app => h.cc_calibrated_grid l s hm d eq c app
  intro x m D xk hm d t a b eq app
  exact h.cc_eventual z.comparison_ready f e l r s hm d (kw _ xk)
    (fun i j => clean x m i j xk hm) eq app

theorem conditional_series_set {F G W Y L R S K J : V}
    (f : z.model.TapeLusin W F) (g : z.model.TapeLusin Y G)
    (c : z.model.CForecast F W L R K) (d : z.model.CForecast G Y L S J)
    (co : z.model.CCoherent R) (co' : z.model.CCoherent S)
    (bound : z.model.CHorizon W Y R S) :
    ∃ A, z.model.CSeries R S W Y K J A := by
  let h := z.model
  let M := z.ops
  obtain ⟨T,tab⟩ := h.cc_series_graph R S
  obtain ⟨A,e⟩ := h.sep K (fun x => E x J ∧ ∃ m, E m M.N ∧ M.App T m x) (by zf_form)
  have good (x) : E x A ↔ E x K ∧ E x J ∧ ∃ m : BN M, h.CSeriesAt R S x m := by
    refine (e x).trans ?_
    constructor
    · rintro ⟨xk,xj,m,hm,t⟩
      exact ⟨xk,xj,⟨m,hm⟩,(tab ⟨m,hm⟩ x (g.sub _ (d.good _ xj))).mp t⟩
    rintro ⟨xk,xj,m,t⟩
    exact ⟨xk,xj,_,m.property,(tab m x (f.sub _ (c.good _ xk))).mpr t⟩
  have unif (k : BN M) : ∃ m : BN M, ∃ O, h.PrefixCap k.val h.tape O ∧
      ∀ x, E x h.tape → ¬ E x O → E x W ∧ E x Y ∧ E x A ∧ h.CSeriesAt R S x m := by
    obtain ⟨m,B,cb,common⟩ := z.conditional_common bound (h.bs k)
    obtain ⟨X,cx,fx⟩ := c.full _ (h.bs (h.bs k)).property
    obtain ⟨D,cd,fd⟩ := d.full _ (h.bs (h.bs k)).property
    obtain ⟨U,cu,xu,du⟩ := h.cap_pair (h.bs k).property cx cd
    obtain ⟨O,cap,bo,uo⟩ := h.cap_pair k.property cb cu
    refine ⟨m,O,cap,?_⟩
    intro x hx no
    have xk := fx _ hx (fun y => no (uo _ (xu _ y)))
    have xj := fd _ hx (fun y => no (uo _ (du _ y)))
    have xw := c.good x xk
    have xy := d.good x xj
    have series := h.cc_series_all c d co co' xw xy (common _ hx (fun y => no (bo _ y)))
    exact ⟨xw,xy,(good _).mpr ⟨xk,xj,m,series⟩,series⟩
  refine ⟨A,good,?_,unif⟩
  intro k hk
  obtain ⟨_,O,cap,w⟩ := unif ⟨k,hk⟩
  exact ⟨O,cap,fun _ x y => (w _ x y).2.2.1⟩

/-- Internal square summability in calibrated grids, simultaneously for
every internal horizon and every positive internal grid denominator.
The graph L records the next input bit. -/
theorem conditional_square_series {F G W Y : V}
    (f : z.model.TapeLusin W F) (g : z.model.TapeLusin Y G)
    (eq : ∀ x u v, z.ops.App F x u → z.ops.App G x v → z.model.SameDegree u v) :
    ∃ L R K S J A, z.model.CBits L ∧
      z.model.CForecast F W L R K ∧ z.model.CForecast G Y L S J ∧
      z.model.CCoherent R ∧ z.model.CCoherent S ∧ z.model.CSeries R S W Y K J A := by
  let h := z.model
  obtain ⟨L,b⟩ := h.cc_bits
  obtain ⟨R,K,c,co⟩ := z.coherent_grid f L
  obtain ⟨S,J,d,co'⟩ := z.coherent_grid g L
  obtain ⟨P,p⟩ := h.program_list
  obtain ⟨D,I,i,all⟩ := z.compare_observations p f g eq
  have panels : h.CPredict F G W Y L R S := by
    apply h.cc_predict b z.comparison_ready c d
    intro k hk
    obtain ⟨O,C,m,cap,w,cmp⟩ := all _ hk
    exact ⟨O,C,m,cap,w,cmp.width,fun _ hl t => h.cc_panels f g c d
      (fun _ a => ((i _).mp (cmp.sub _ a)).1) (fun _ a => ((i _).mp (cmp.sub _ a)).2)
        cmp.width cmp.equal hl t⟩
  obtain ⟨A,series⟩ := z.conditional_series_set f g c d co co' (h.cc_horizon c d panels)
  exact ⟨L,R,K,S,J,A,b,c,d,co,co',series⟩

end IU872.ZF.ZFAD
