import PullbackFormula1796

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 24000000
set_option maxRecDepth 8000

namespace IU1796.History
open IU16410 IU16410.ZFCModel IU16410.SINMetric IU16411 IU1796.Ground Classical
variable {M : ZFCModel.{0}} {X k : M.obj}

variable {A N w V F C D E W b x Y L R U : M.obj}

theorem Basic.normalize (h : Basic M M.K M.omega X N F W A D)
    (cal : Calculus M X V F) (s : M.sub A N) (mw : M.Map w A M.omega)
    (space : ∀ u, M.mem u W ↔ M.Map u N X) :
    ∃ E, M.mem E F ∧ Certified M X V F N w A E ∧ Decodes M V W w E D := by
  obtain ⟨r,f,j,k,C,mr,mf,l,mj,mk,a,hc,⟨y,hy,sub⟩,d⟩ := h
  have nf : Naming M F N r f := ⟨mf,fun _ hi => l _ _ (mf.2 _ hi).2⟩
  have eq := (subst_iff mf mj (widen mk s)).mp a
  have spot (u) (hu : M.mem u M.omega) :
      Spot M A w f (M.app w (M.app k u)) (M.app j u) :=
    ⟨_,(mk.2 _ hu).1,(eq _ hu).symm ▸ (mf.2 _ (mj.2 _ hu).1).2,(mw.2 _ (mk.2 _ hu).1).2⟩
  obtain ⟨E,e,p⟩ := pullback cal hc mw mk
  refine ⟨E,e,⟨r,f,mr,nf,?_,?_⟩,pull_decode cal hc mw mk s space p d⟩
  · intro x hx v
    have hit := (fits_iff ((cal.space _).mp hx) mr nf mw A).mp v
    have val := (subst_iff mr mj (cal.semantics _ hc _ hy)).mp sub
    exact (p x hx).mpr ⟨y,hy,fun u hu => (val _ hu).trans (hit _ _ (spot u hu)).symm⟩
  · intro x z hx hz v
    have m := cal.sets _ e _ hx
    have hit := (same_iff ((cal.space _).mp m) ((cal.space _).mp hz) mw A f).mp v
    obtain ⟨u,t,g⟩ := (p _ m).mp hx
    exact (p z hz).mpr ⟨u,t,fun i hi => (g _ hi).trans (hit _ _ (spot i hi))⟩

theorem normalize_family (tab : CertTable M X V F N A w R) (cal : Calculus M X V F)
    (s : M.sub A N) (mw : M.Map w A M.omega) (space : ∀ u, M.mem u W ↔ M.Map u N X)
    (fin : FiniteSet M U) (all : ∀ D, M.mem D U → Basic M M.K M.omega X N F W A D) :
    ∃ B, FiniteSet M B ∧ M.sub B F ∧ (∀ E, M.mem E B → M.atPair R A E) ∧
      ∀ D, M.mem D U → ∃ E, M.mem E B ∧ Decodes M V W w E D := by
  obtain ⟨B,c⟩ := M.cut F (push R (push A (push U (push V (push W (M.env w))))))
    (fun s => M.atPair (s 1) (s 2) (s 0) ∧ ∃ D, M.mem D (s 3) ∧
      Decodes M (s 4) (s 5) (s 6) (s 0) D) (by unfold Decodes Realizes; sets16410)
  change ∀ E, M.mem E B ↔ M.mem E F ∧ M.atPair R A E ∧ ∃ D, M.mem D U ∧
    Decodes M V W w E D at c
  have sub : M.sub B F := fun _ h => ((c _).mp h).1
  refine ⟨B,?_,sub,fun _ h => ((c _).mp h).2.1,?_⟩
  · obtain ⟨T,t⟩ := M.relate B U (push V (push W (M.env w)))
      (fun s => Decodes M (s 2) (s 3) (s 4) (s 0) (s 1)) (by unfold Decodes Realizes; sets16410)
    change M.Rel B U T (Decodes M V W w) at t
    have bound : M.AtMost B U := by
      apply disjoint_codes t (fun _ h => ((c _).mp h).2.2)
      intro E H D he hh _ u v
      apply M.laws.ext
      intro x
      by_cases yes : M.mem x V
      · obtain ⟨Y,m,b⟩ := realize_slots mw ((cal.space _).mp yes) N
        have hy := (space _).mpr m
        exact (u x Y yes hy b).trans (v x Y yes hy b).symm
      · exact ⟨fun q => (yes (cal.sets _ (sub _ he) _ q)).elim,
          fun q => (yes (cal.sets _ (sub _ hh) _ q)).elim⟩
    obtain ⟨n,hn,f⟩ := fin
    exact finite_of_le (ZFCModel.trans bound (small_of_equinum f)) hn
  · intro D hd
    obtain ⟨E,e,a,d⟩ := (all _ hd).normalize cal s mw space
    exact ⟨E,(c _).mpr ⟨e,(tab _ _ (fun _ t => t) e).mpr a,D,hd,d⟩,d⟩

def FIP (M : ZFCModel.{0}) (W L : M.obj) :=
  ∀ U, M.sub U L → FiniteSet M U → ∃ Y, M.mem Y W ∧ ∀ D, M.mem D U → M.mem Y D

theorem diagram_fip (cal : Calculus M X V F) (names : Alphabet M X F N)
    (ne : ∃ x, M.mem x V) (space : ∀ u, M.mem u W ↔ M.Map u N X)
    (d : Diagrams M X N F W L) : FIP M W L := by
  intro U l fin
  obtain ⟨A,s,b,p⟩ := combined_support d fin l
  have size : M.AtMost A M.omega := by
    obtain ⟨n,hn,e⟩ := b
    exact ZFCModel.trans (small_of_equinum e) (sub_bound (M.omega_ord.1 _ hn))
  obtain ⟨w,mw,inj⟩ := size
  obtain ⟨R,t⟩ := certificate_table M X V F N A w
  obtain ⟨B,hb,u,v,e⟩ := normalize_family t cal s mw space fin p
  obtain ⟨x,hx,g⟩ := satisfy_all t cal names s ne mw inj b B hb u v
  obtain ⟨Y,m,r⟩ := realize_slots mw ((cal.space _).mp hx) N
  have hy := (space _).mpr m
  refine ⟨Y,hy,fun D hd => ?_⟩
  obtain ⟨E,he,c⟩ := e D hd
  exact (c _ _ hx hy r).mp (g _ he)

end IU1796.History
