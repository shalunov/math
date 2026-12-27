import IU11121FreshSplit
set_option maxHeartbeats 16000000
set_option maxRecDepth 5500
open IU16410 IU16410.ZFCModel
namespace IU11121.Spectra.Recursive.Fresh

noncomputable section
variable {V : ZFCModel.{0}} {j k x y b c u v w a d e f g p q r t s i n l h z o m : V.obj}
variable {S T U A B C D E F I J K L X Y Z Q μ ν ρ : V.obj}

def Stable (V : ZFCModel.{0}) (x B U c : V.obj) : Prop :=
  ∀ z y, V.mem z x → V.mem y x → (V.mem z B ↔ V.mem y B) →
    (∀ i a, V.atPair U i a → (V.mem z a ↔ V.mem y a)) → (V.mem z c ↔ V.mem y c)

def Decided (V : ZFCModel.{0}) (c U n k : V.obj) : Prop :=
  ∀ i a, V.mem i n → ¬ V.mem i k → V.atPair U i a →
    V.sub c a ∨ Disjoint V.toSets c a

def LocalBound (V : ZFCModel.{0}) (x b μ U A B L q r : V.obj) : Prop :=
  ∀ c u d, V.mem c b → V.sub c B → Stable V x B U c → V.mem u L →
    Cup V u A d → V.sub (V.app μ d) q → Compare V μ c d r

theorem decided_bound (pr : Probability V.toSets x b μ) (mono : Mono V b μ)
    (mU : V.Map U V.omega b) (mA : V.Map A V.omega b) (hr : V.mem r b)
    (hn : V.mem n V.omega) (fn : ∀ u, V.sub u n → V.mem u L)
    (guard : Guard V x L μ U A q E) (hF : V.mem F b) (win : Window V n U A E F)
    (law : LocalBound V x b μ U A B L q r)
    (hc : V.mem c b) (cb : V.sub c B) (ce : V.sub c E) (st : Stable V x B U c)
    (dec : Decided V c U n V.empty) : Compare V μ c F r := by
  obtain ⟨d,hd,df⟩ := cap_event pr.1 hc hF
  obtain ⟨e,he,er⟩ := cap_event pr.1 hc hr
  apply (compare_iff pr hc hF hr df er).mpr
  by_cases ne : ∃ z, V.mem z c
  · obtain ⟨u,hu⟩ := V.cut n (push U (V.env c))
      (fun z => ∃ a, V.atPair (z 1) (z 0) a ∧ V.sub (z 2) a) (by sets16410)
    change ∀ i, V.mem i u ↔ V.mem i n ∧ ∃ a, V.atPair U i a ∧ V.sub c a at hu
    have un : V.sub u n := fun _ h => ((hu _).mp h).1
    have ul := fn u un
    have sn := V.omega_ord.1 n hn
    have su : V.sub u V.omega := fun _ h => sn _ (un _ h)
    obtain ⟨a,ha,ca⟩ := slice_cup pr.1 (sub_bound su) mA su
    obtain ⟨z,hz⟩ := ne
    have cheap : Cheap V μ A u q := by
      apply ((guard z).mp (ce z hz)).2 u ul
      intro i v hi iv
      obtain ⟨_,l,m,h⟩ := (hu i).mp hi
      exact ((map_at mU m).symm.trans (map_at mU iv)) ▸ h z hz
    obtain ⟨_,mμ⟩ := pr.2.1
    have cmp := law c u a hc cb st ul ca (cheap a _ ca (mμ.2 _ ha).2)
    obtain ⟨v,hv,va⟩ := cap_event pr.1 hc ha
    have sv : V.sub d v := by
      intro y hy
      obtain ⟨yc,yf⟩ := (df y).mp hy
      obtain ⟨_,i,hi,yi,ya⟩ := ((window_iff mU mA sn).mp win y).mp yf
      have pa := (mU.2 _ (sn _ hi)).2
      have incl := (dec i _ hi (V.laws.empty_spec _) pa).resolve_right (fun h => h y yc yi)
      exact (va y).mpr ⟨yc,((cup_iff mA su).mp ca y).mpr
        ⟨i,(hu i).mpr ⟨hi,_,pa,incl⟩,ya⟩⟩
    exact fun _ h => (compare_iff pr hc ha hr va er).mp cmp _ (mono _ _ hd hv sv _ h)
  exact mono _ _ hd he (fun z h => (ne ⟨z,((df z).mp h).1⟩).elim)

theorem prefix_bound (pr : Probability V.toSets x b μ) (mono : Mono V b μ) (plus : Plus V)
    (mU : V.Map U V.omega b) (mA : V.Map A V.omega b) (hr : V.mem r b)
    (hn : V.mem n V.omega) (fn : ∀ u, V.sub u n → V.mem u L)
    (guard : Guard V x L μ U A q E) (hF : V.mem F b) (win : Window V n U A E F)
    (law : LocalBound V x b μ U A B L q r)
    (hc : V.mem c b) (cb : V.sub c B) (ce : V.sub c E) (st : Stable V x B U c) :
    Compare V μ c F r := by
  let P (z : Nat → V.obj) := ∀ d, V.mem d (z 1) → V.sub d (z 2) → V.sub d (z 3) →
    Stable V (z 4) (z 2) (z 5) d → Decided V d (z 5) (z 6) (z 0) →
    Compare V (z 7) d (z 8) (z 9)
  let s := push b (push B (push E (push x (push U (push n (push μ (push F (V.env r))))))))
  have defn : V.D P := by
    unfold P Stable Decided Disjoint Compare Cap
    sets16410
  have base : P (push V.empty s) := fun _ hd db de ds dec =>
    decided_bound pr mono mU mA hr hn fn guard hF win law hd db de ds dec
  have step (k) (hk : V.mem k V.omega) (ih : P (push k s)) : P (push (V.succ k) s) := by
    change ∀ d, V.mem d b → V.sub d B → V.sub d E → Stable V x B U d →
      Decided V d U n k → Compare V μ d F r at ih
    change ∀ d, V.mem d b → V.sub d B → V.sub d E → Stable V x B U d →
      Decided V d U n (V.succ k) → Compare V μ d F r
    intro d hd db de ds dec
    obtain ⟨ha,ka⟩ := mU.2 _ hk
    obtain ⟨u,hu,cu⟩ := cap_event pr.1 hd ha
    obtain ⟨v,cv⟩ := difference V.laws d (V.app U k)
    have hv := pr.1.2.2.1 _ _ _ hd ha cv
    have part (t) (ht : V.mem t b) (td : V.sub t d) (ts : Stable V x B U t)
        (choice : V.sub t (V.app U k) ∨ Disjoint V.toSets t (V.app U k)) :
        Compare V μ t F r := by
      refine ih t ht (fun _ h => db _ (td _ h)) (fun _ h => de _ (td _ h)) ts ?_
      intro i a hi ni pa
      by_cases eq : i = k
      · subst i
        rw [← map_at mU pa]
        exact choice
      have is : ¬ V.mem i (V.succ k) := fun h => ((V.mem_succ k i).mp h).elim ni eq
      exact (dec i a hi is pa).imp (fun h z hz => h z (td _ hz)) (fun h z hz => h z (td _ hz))
    apply compare_split pr plus hd hr hF hu hv cu cv
    · apply part u hu (fun z h => ((cu z).mp h).1) _ (.inl (fun z h => ((cu z).mp h).2))
      intro z y hz hy bb eq
      rw [cu,cu]
      exact and_congr (ds z y hz hy bb eq) (eq k _ ka)
    · apply part v hv (fun z h => ((cv z).mp h).1) _ (.inr (fun z h => ((cv z).mp h).2))
      intro z y hz hy bb eq
      rw [cv,cv]
      exact and_congr (ds z y hz hy bb eq) (not_congr (eq k _ ka))
  exact V.induct s P defn base step n hn c hc cb ce st (fun i _ hi no _ => (no hi).elim)

end
end IU11121.Spectra.Recursive.Fresh
