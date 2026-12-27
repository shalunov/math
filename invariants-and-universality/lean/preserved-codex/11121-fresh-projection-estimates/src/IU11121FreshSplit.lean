import IU11121FreshGuard
set_option maxHeartbeats 16000000
set_option maxRecDepth 5500
open IU16410 IU16410.ZFCModel
namespace IU11121.Spectra.Recursive.Fresh

noncomputable section
variable {V : ZFCModel.{0}} {j k x y b c u v w a d e f g p q r t s i n l h z o m : V.obj}
variable {S T U A B C D E F I J K L X Y Z Q μ ν ρ : V.obj}

def Mono (V : ZFCModel.{0}) (b μ : V.obj) : Prop :=
  ∀ a d, V.mem a b → V.mem d b → V.sub a d → V.sub (V.app μ a) (V.app μ d)

def Plus (V : ZFCModel.{0}) : Prop :=
  ∀ a d e u v w, Cut V.toSets a → Cut V.toSets d → Cut V.toSets e →
    Cut V.toSets u → Cut V.toSets v → Cut V.toSets w →
    Add V.toSets a d e → Add V.toSets u v w → V.sub a u → V.sub d v → V.sub e w

def Compare (V : ZFCModel.{0}) (μ c F r : V.obj) : Prop :=
  ∀ d e u v, Cap V c F d → Cap V c r e → V.atPair μ d u → V.atPair μ e v → V.sub u v

theorem cap_mem (sig : Sigma V.toSets x b) (ha : V.mem a b) (hd : V.mem d b)
    (cap : Cap V a d e) : V.mem e b := by
  obtain ⟨t,ht,ct⟩ := cap_event sig ha hd
  exact (V.laws.ext t e (fun z => (ct z).trans (cap z).symm)) ▸ ht

theorem compare_iff (pr : Probability V.toSets x b μ) (hc : V.mem c b)
    (hF : V.mem F b) (hr : V.mem r b) (dF : Cap V c F d) (er : Cap V c r e) :
    Compare V μ c F r ↔ V.sub (V.app μ d) (V.app μ e) := by
  obtain ⟨_,mμ⟩ := pr.2.1
  refine ⟨fun h => h _ _ _ _ dF er (mμ.2 _ (cap_mem pr.1 hc hF dF)).2
    (mμ.2 _ (cap_mem pr.1 hc hr er)).2,?_⟩
  intro h t u z w ct cu tz uw
  have a := V.laws.ext t d (fun y => (ct y).trans (dF y).symm)
  have l := V.laws.ext u e (fun y => (cu y).trans (er y).symm)
  rw [← map_at mμ tz,← map_at mμ uw,a,l]
  exact h

theorem cap_split (pr : Probability V.toSets x b μ) (_hc : V.mem c b)
    (hF : V.mem F b) (hu : V.mem u b) (hv : V.mem v b)
    (cu : Cap V c a u) (cv : Diff V.toSets c a v)
    (df : Cap V c F d) (eu : Cap V u F e) (wv : Cap V v F w) :
    Add V.toSets (V.app μ e) (V.app μ w) (V.app μ d) := by
  have h := pr.2.2.2.2.2.1 e w d (cap_mem pr.1 hu hF eu) (cap_mem pr.1 hv hF wv)
  refine h (fun z he hw => ((cv z).mp ((wv z).mp hw).1).2 ((cu z).mp ((eu z).mp he).1).2) ?_
  intro z
  rw [eu,wv,cu,cv,df]
  constructor
  · rintro ⟨hz,hf⟩
    exact (Classical.em (V.mem z a)).imp (fun h => ⟨⟨hz,h⟩,hf⟩) (fun h => ⟨⟨hz,h⟩,hf⟩)
  exact fun h => h.elim (fun h => ⟨h.1.1,h.2⟩) (fun h => ⟨h.1.1,h.2⟩)

theorem compare_split (pr : Probability V.toSets x b μ) (plus : Plus V)
    (hc : V.mem c b) (hr : V.mem r b) (hF : V.mem F b) (hu : V.mem u b) (hv : V.mem v b)
    (cu : Cap V c a u) (cv : Diff V.toSets c a v)
    (iu : Compare V μ u F r) (iv : Compare V μ v F r) : Compare V μ c F r := by
  obtain ⟨d,hd,df⟩ := cap_event pr.1 hc hF
  obtain ⟨e,he,er⟩ := cap_event pr.1 hc hr
  obtain ⟨l,hl,lf⟩ := cap_event pr.1 hu hF
  obtain ⟨m,hm,mf⟩ := cap_event pr.1 hv hF
  obtain ⟨s,hs,sr⟩ := cap_event pr.1 hu hr
  obtain ⟨t,ht,tr⟩ := cap_event pr.1 hv hr
  have ct := pr.2.2.1
  exact (compare_iff pr hc hF hr df er).mpr
    (plus _ _ _ _ _ _ (ct _ hl) (ct _ hm) (ct _ hd) (ct _ hs) (ct _ ht) (ct _ he)
      (cap_split pr hc hF hu hv cu cv df lf mf) (cap_split pr hc hr hu hv cu cv er sr tr)
      ((compare_iff pr hu hF hr lf sr).mp iu) ((compare_iff pr hv hF hr mf tr).mp iv))

end
end IU11121.Spectra.Recursive.Fresh
