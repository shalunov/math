import IU822Clopens
import IU822Limits

namespace IU822Internal
open FirstOrder FirstOrder.Language Oracle StrategyCoding DiagProb IU822Internal.Maximal MeasureLimits OpenRead
universe u
variable {M : Type u} [L.Structure M]

def coversOpen (X U : M) : Prop := openCantor U ∧ borel U ∧ sub X U

def forcedLevel (μ X e a : M) : Prop :=
  ∀ U v, coversOpen X U → app μ U v → app v a e

def lowCover (μ X b U : M) : Prop :=
  coversOpen X U ∧ ∃ o i t f e a v, zero o ∧ succ o i ∧ succ i t ∧ succ t f ∧
    fraction f e ∧ app b f e ∧ nat a ∧ app μ U v ∧ ∃ j, succ a j ∧ ¬ app v j e ∧
      (zero a ∨ forcedLevel μ X e a)

def closeCode (U t : M) : Prop :=
  ∃ X, (∀ r, mem r X ↔ binary r ∧ ¬ mem r U) ∧ closedCantor X ∧ binary t ∧
    ∀ k, nat k → ∀ b, app t k b ↔ bit b ∧ (zero b ↔ ∃ r n, mem r X ∧ prefixCode r n k)

def admissibleOpen (μ F B k U : M) : Prop :=
  ∃ X b, app F k X ∧ app B k b ∧ lowCover μ X b U

def coverPair (μ F B q : M) : Prop :=
  ∃ k t U, orderedPair q k t ∧ nat k ∧ admissibleOpen μ F B k U ∧ closeCode U t

def coverChoice (μ F B S k U : M) : Prop :=
  admissibleOpen μ F B k U ∧ ∃ t, app S k t ∧ closeCode U t

def choiceIndex (μ F B S k p : M) : Prop :=
  ∃ U, orderedPair p k U ∧ coverChoice μ F B S k U

end IU822Internal


namespace IU822Internal.Code
universe u
variable {α : Type} {M : Type u} [L.Structure M]
open Oracle StrategyCoding DiagProb IU822Internal.Maximal MeasureLimits OpenRead

theorem dcoversOpen (X U : α) :
    Expressible (M := M) (fun valuation => coversOpen (valuation X) (valuation U)) :=
  dand (dopenCantor U) (dand (dborel U) (dsub X U))

theorem dforcedLevel (μ X e a : α) :
    Expressible (M := M) (fun valuation => forcedLevel (valuation μ) (valuation X) (valuation e) (valuation a)) :=
  dall (dall (dimp (dcoversOpen (.inl (.inl X)) (.inl (.inr ()))) (dimp (dapp (.inl (.inl μ)) (.inl (.inr ())) (.inr ())) (dapp (.inr ()) (.inl (.inl a)) (.inl (.inl e))))))

theorem dlowCover (μ X b U : α) :
    Expressible (M := M) (fun valuation => lowCover (valuation μ) (valuation X) (valuation b) (valuation U)) :=
  dand (dcoversOpen X U) (dex (dex (dex (dex (dex (dex (dex (dand (dzero (.inl (.inl (.inl (.inl (.inl (.inl (.inr ())))))))) (dand (dsucc (.inl (.inl (.inl (.inl (.inl (.inl (.inr ()))))))) (.inl (.inl (.inl (.inl (.inl (.inr ()))))))) (dand (dsucc (.inl (.inl (.inl (.inl (.inl (.inr ())))))) (.inl (.inl (.inl (.inl (.inr ())))))) (dand (dsucc (.inl (.inl (.inl (.inl (.inr ()))))) (.inl (.inl (.inl (.inr ()))))) (dand (dfraction (.inl (.inl (.inl (.inr ())))) (.inl (.inl (.inr ())))) (dand (dapp (.inl (.inl (.inl (.inl (.inl (.inl (.inl b))))))) (.inl (.inl (.inl (.inr ())))) (.inl (.inl (.inr ())))) (dand (dnat (.inl (.inr ()))) (dand (dapp (.inl (.inl (.inl (.inl (.inl (.inl (.inl μ))))))) (.inl (.inl (.inl (.inl (.inl (.inl (.inl U))))))) (.inr ())) (dex (dand (dsucc (.inl (.inl (.inr ()))) (.inr ())) (dand (dnot (dapp (.inl (.inr ())) (.inr ()) (.inl (.inl (.inl (.inr ())))))) (dor (dzero (.inl (.inl (.inr ())))) (dforcedLevel (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl μ)))))))) (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl X)))))))) (.inl (.inl (.inl (.inr ())))) (.inl (.inl (.inr ())))))))))))))))))))))))

theorem dcloseCode (U t : α) :
    Expressible (M := M) (fun valuation => closeCode (valuation U) (valuation t)) :=
  dex (dand (dall (diff (dmem (.inr ()) (.inl (.inr ()))) (dand (dbinary (.inr ())) (dnot (dmem (.inr ()) (.inl (.inl U))))))) (dand (dclosedCantor (.inr ())) (dand (dbinary (.inl t)) (dall (dimp (dnat (.inr ())) (dall (diff (dapp (.inl (.inl (.inl t))) (.inl (.inr ())) (.inr ())) (dand (dbit (.inr ())) (diff (dzero (.inr ())) (dex (dex (dand (dmem (.inl (.inr ())) (.inl (.inl (.inl (.inl (.inr ())))))) (dprefixCode (.inl (.inr ())) (.inr ()) (.inl (.inl (.inl (.inr ())))))))))))))))))

theorem dadmissibleOpen (μ F B k U : α) :
    Expressible (M := M) (fun valuation => admissibleOpen (valuation μ) (valuation F) (valuation B) (valuation k) (valuation U)) :=
  dex (dex (dand (dapp (.inl (.inl F)) (.inl (.inl k)) (.inl (.inr ()))) (dand (dapp (.inl (.inl B)) (.inl (.inl k)) (.inr ())) (dlowCover (.inl (.inl μ)) (.inl (.inr ())) (.inr ()) (.inl (.inl U))))))

theorem dcoverPair (μ F B q : α) :
    Expressible (M := M) (fun valuation => coverPair (valuation μ) (valuation F) (valuation B) (valuation q)) :=
  dex (dex (dex (dand (dorderedPair (.inl (.inl (.inl q))) (.inl (.inl (.inr ()))) (.inl (.inr ()))) (dand (dnat (.inl (.inl (.inr ())))) (dand (dadmissibleOpen (.inl (.inl (.inl μ))) (.inl (.inl (.inl F))) (.inl (.inl (.inl B))) (.inl (.inl (.inr ()))) (.inr ())) (dcloseCode (.inr ()) (.inl (.inr ()))))))))

theorem dcoverChoice (μ F B S k U : α) :
    Expressible (M := M) (fun valuation => coverChoice (valuation μ) (valuation F) (valuation B) (valuation S) (valuation k) (valuation U)) :=
  dand (dadmissibleOpen μ F B k U) (dex (dand (dapp (.inl S) (.inl k) (.inr ())) (dcloseCode (.inl U) (.inr ()))))

theorem dchoiceIndex (μ F B S k p : α) :
    Expressible (M := M) (fun valuation => choiceIndex (valuation μ) (valuation F) (valuation B) (valuation S) (valuation k) (valuation p)) :=
  dex (dand (dorderedPair (.inl p) (.inl k) (.inr ())) (dcoverChoice (.inl μ) (.inl F) (.inl B) (.inl S) (.inl k) (.inr ())))

end IU822Internal.Code

namespace IU822Internal
open FirstOrder FirstOrder.Language Oracle StrategyCoding DiagProb Code IU822Internal.Maximal MeasureLimits OpenRead
universe u
variable {M : Type u} [L.Structure M]

theorem zf_lowCover (h : M ⊨ zf) {μ X b : M} (hm : borelProbability μ)
    (hx : cantorSubset X) (hb : unitCut b) (hp : ¬zero b) : ∃ U, lowCover μ X b U := by
  obtain ⟨o,ho⟩ := zf_empty h
  obtain ⟨i,hi⟩ := zf_succ h o
  obtain ⟨t,ht⟩ := zf_succ h i
  obtain ⟨f,hf⟩ := zf_succ h t
  have hn := ((zero.nat h ho |>.succ h hi).succ h ht).succ h hf
  obtain ⟨e,hfe,hbe⟩ := positive_scale h hb hp hn
  obtain ⟨C,hC⟩ := zf_binaryCarrier h
  have hc := zf_borel_full h hC
  have hcov : coversOpen X C := ⟨⟨hc.1,fun _ _ => ⟨o,zero.nat h ho,
    fun x hr _ => (hC x).mpr hr⟩⟩,hc,fun x hr => (hC x).mpr (hx x hr)⟩
  obtain ⟨v,hv,hcut,_⟩ := hm.value hc
  by_contra hbad
  have hd : (Set.univ : Set M).Definable₁ L {a | zero a ∨ forcedLevel μ X e a} :=
    parameters (M := M) (n := 3) (k := 1)
      (dor (dzero (α := Fin 3 ⊕ Fin 1) (.inr 0))
        (dforcedLevel (α := Fin 3 ⊕ Fin 1) (.inl 0) (.inl 1) (.inl 2) (.inr 0))) ![μ,X,e]
  have he : zero e ∨ forcedLevel μ X e e := by
    refine zf_induction h hd (fun _ hz => .inl hz) ?_ e hfe.2.1
    intro a j ha ih haj
    right
    intro U u hu hvu
    by_contra hlow
    exact hbad ⟨U,hu,o,i,t,f,e,a,u,ho,hi,ht,hf,hfe,hbe,ha,hvu,j,haj,hlow,ih⟩
  exact zf_no_mem_self h e (app_fraction hcut (he.resolve_left hfe.2.2 C v hcov hv)).2

theorem separated_scale (h : M ⊨ zf) {x b t f e : M} (hx : unitCut x)
    (hb : unitCut b) (ht : nat t) (hf : succ t f) (hfe : fraction f e)
    (hbe : app b f e) (hxe : ¬app x t e) : sub x b := by
  apply cut_sub h hx
  intro a d ha
  have had := (app_fraction hx ha).1
  obtain ⟨u,hu⟩ := zf_mul h had.1 hfe.2.1
  obtain ⟨v,hv⟩ := zf_mul h hfe.1 had.2.1
  obtain ⟨w,hw⟩ := zf_mul h ht had.2.1
  rcases comparable h hv.nat.2.2 hu.nat.2.2 with hle | hlt
  · have hwu := hle.subset h hu.nat.2.2 w (mul_strict h hf hw hv had.2.2)
    exact (hxe ((hx.2 _ _ ⟨ht,hfe.2⟩).mpr ⟨a,d,had,ha,w,u,hw,hu,hwu⟩)).elim
  · exact (hb.2 _ _ had).mpr ⟨f,e,hfe,hbe,u,v,hu,hv,hlt⟩

theorem scale_bound (h : M ⊨ zf) {μ b U W Y y : M}
    (hm : borelProbability μ) (hb : unitCut b)
    {o i t f e a v j : M} (ho : zero o) (hi : succ o i) (ht : succ i t) (hf : succ t f)
    (hfe : fraction f e) (hbe : app b f e) (ha : nat a) (hv : app μ U v)
    (haj : succ a j) (hsmall : ¬ app v j e)
    (hw : borel W) (he : sub W U) (hy : app μ Y y)
    (hY : ∀ r, mem r Y ↔ mem r U ∧ ¬mem r W)
    (hlevel : zero a ∨ ∃ w, app μ W w ∧ app w a e) : sub y b := by
  obtain ⟨w,hwv,_,hu⟩ := hm.value hw
  obtain ⟨V,u,_,hV,hvu,hs⟩ := two_term h hm hwv hy (fun r hr h' => ((hY r).mp h').2 hr)
  have eq := zf_extensionality h V U (fun r => (hV r).trans
    ⟨fun h' => h'.elim (he r) (fun h' => ((hY r).mp h').1),
     fun hr => or_iff_not_imp_left.mpr (fun hn => (hY r).mpr ⟨hr,hn⟩)⟩)
  subst V
  have ev := measure_unique hm hvu hv
  subst u

  have hnt := (zero.nat h ho |>.succ h hi).succ h ht
  apply separated_scale h (cut_of_value hm hy) hb hnt hf hfe hbe
  intro hbig
  apply hsmall
  have hnj := ha.succ h haj
  obtain ⟨d,hjd⟩ := zf_succ h j
  have hnd := hnj.succ h hjd
  have hadd := zf_add_succ h (zf_add_succ h (zf_add_zero h ha ho) hi haj) ht hjd
  obtain ⟨p,hp⟩ := zf_mul h hnj hfe.2.1
  obtain ⟨q,hq⟩ := zf_mul h hnd hfe.2.1
  refine (hs j e ⟨hnj,hfe.2⟩).mpr
    ⟨a,t,e,d,⟨ha,hfe.2⟩,⟨hnt,hfe.2⟩,?_,.inr hbig,hadd,
      p,q,hp,hq,mul_strict h hjd hp hq hfe.2.2⟩
  rcases hlevel with hz | ⟨w',hw',hw'a⟩
  · exact .inl hz
  · exact .inr (hu w' hw' ▸ hw'a)

end IU822Internal
