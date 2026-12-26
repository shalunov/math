import IU311Indices
open IU16410 IU823FO
noncomputable section
namespace IU311Internal
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 1600000
set_option maxRecDepth 2800

def chartWord (M : Model.{u}) (d u f x : M.obj) :=
  cut M M.omega fun a => ∃ i, Free M d u i ∧ ∃ k : N M,
    (atBit M f i k).v = a ∧ M.mem k.v (read M x i)

variable {d u f x y : M.obj}

theorem chart_bit (h : Indices M d u f) {i : M.obj} (hi : Free M d u i)
    (x : M.obj) (k : N M) :
    M.mem (atBit M f i k).v (chartWord M d u f x) ↔ M.mem k.v (read M x i) := by
  unfold chartWord Free Sets.atPair atBit
  rw [mem_cut _ (by obj311),and_iff_right (N.ok _)]
  refine ⟨?_,fun hk => ⟨i,hi,k,rfl,hk⟩⟩
  rintro ⟨j,hj,l,e,r⟩
  obtain ⟨rfl,rfl⟩ := h.inj j i hj hi l k (N.ext e)
  exact r

theorem chart_valid (d u f x : M.obj) : M.mem (chartWord M d u f x) (Cantor M) := by
  apply (M.power_spec _ _).mpr
  intro a h
  unfold chartWord Free Sets.atPair atBit at h
  rw [mem_cut _ (by obj311)] at h
  exact h.1

theorem chart_injective (h : Indices M d u f)
    (hx : Fits M d u x) (hy : Fits M d u y)
    (e : chartWord M d u f x = chartWord M d u f y) : x = y := by
  apply On.ext hx.1.1 hy.1.1
  intro i hi
  by_cases hm : ∃ z, M.atPair u i z
  · obtain ⟨z,hz⟩ := hm
    exact (read_on hx.1.1 (hx.2 _ hz)).trans (read_on hy.1.1 (hy.2 _ hz)).symm
  have fi : Free M d u i := ⟨hi,hm⟩
  apply near_all (hx.1.2 _ hi) (hy.1.2 _ hi)
  intro _ k _
  rw [← chart_bit h fi,← chart_bit h fi,e]

theorem chart_onto (h : Indices M d u f) (hx : Fits M d u x) (r : Real M) :
    ∃ y, Fits M d u y ∧ chartWord M d u f y = r.v := by
  let extract (i : M.obj) := cut M M.omega fun k => M.mem (atBit M f i (asN M k)).v r.v
  obtain ⟨y,hy,he⟩ := map_exists d (f:=fun i =>
    if Free M d u i then extract i else read M x i)
    (by apply V.ite; · unfold Free Sets.atPair; obj311
        · unfold extract atBit; obj311
        · obj311)
  have ok : Fits M d u y := by
    refine ⟨⟨hy,fun i hi => ?_⟩,fun z hz => ?_⟩
    · rw [he _ hi]
      split
      · apply (M.power_spec _ _).mpr
        intro k hk
        unfold extract atBit at hk
        rw [mem_cut _ (by obj311)] at hk
        exact hk.1
      · exact hx.1.2 _ hi
    · obtain ⟨i,hi,rfl⟩ := (hx.1.1 _).mp (hx.2 _ hz)
      have no : ¬ Free M d u i := fun a => a.2 ⟨_,hz⟩
      exact (hy _).mpr ⟨_,hi,by rw [he _ hi,ite_eq_right no]⟩
  refine ⟨y,ok,near_all (chart_valid _ _ _ _) ((real_iff _ _).mpr ⟨r,rfl⟩) ?_⟩
  intro _ n _
  obtain ⟨i,hi,k,rfl⟩ := h.onto n
  rw [chart_bit h hi,he _ hi.1,ite_eq_left hi]
  unfold extract atBit
  rw [mem_cut _ (by obj311),and_iff_right k.ok,asN_v]

theorem chart_first (h : Indices M d u f) (n : N M) :
    ∃ a, Small M a ∧ M.sub a d ∧ ∃ l : N M, ∀ j : N M, j < n →
      ∃ i, M.mem i a ∧ Free M d u i ∧ ∃ k, k < l ∧ atBit M f i k = j := by
  apply D.ind (r:=fun n => ∃ a, Small M a ∧ M.sub a d ∧ ∃ l : N M, ∀ j : N M, j < n →
    ∃ i, M.mem i a ∧ Free M d u i ∧ ∃ k, k < l ∧ atBit M f i k = j)
    _ ⟨_,small_empty M,empty_sub _,0,fun j hj => (lt0 _ hj).elim⟩ _ n
  · unfold Free Sets.atPair atBit
    obj311
  rintro m ⟨a,ha,ad,l,ih⟩
  obtain ⟨i,hi,k,ek⟩ := h.onto m
  obtain ⟨p,hl,hk⟩ : ∃ p, l ≤ p ∧ k < p := by
    rcases split_lt k l with e|e
    · exact ⟨l,refl _,e⟩
    · exact ⟨S k,ll e (le_of_lt (next _)),next _⟩
  refine ⟨_,ha.add i,fun j hj => ((adjoin_iff _ _ _).mp hj).elim (ad j)
    (fun e => e.symm ▸ hi.1),p,fun j hj => ?_⟩
  rcases ltS.mp hj with rfl|e
  · exact ⟨_,(adjoin_iff _ _ _).mpr (.inr rfl),hi,_,hk,ek⟩
  obtain ⟨v,hv,hf,t,ht,e⟩ := ih j e
  exact ⟨_,(adjoin_iff _ _ _).mpr (.inl hv),hf,_,tll ht hl,e⟩

theorem chart_bound (f : M.obj) {a : M.obj} (ha : Small M a) (l : N M) :
    ∃ n : N M, ∀ i, M.mem i a → ∀ k : N M, k < l → atBit M f i k < n := by
  apply ha.induct (P:=fun a => ∃ n : N M, ∀ i, M.mem i a → ∀ k : N M, k < l → atBit M f i k < n)
  · unfold atBit
    obj311
  · exact ⟨0,fun _ h => (M.empty_spec _ h).elim⟩
  rintro a _ ⟨n,ih⟩ i _ _
  have single : ∃ m : N M, n ≤ m ∧ ∀ k : N M, k < l → atBit M f i k < m := by
    apply D.ind (r:=fun l => ∃ m : N M, n ≤ m ∧ ∀ k : N M, k < l → atBit M f i k < m)
      _ ⟨n,refl _,fun k hk => (lt0 _ hk).elim⟩ _ l
    · unfold atBit
      obj311
    rintro k ⟨m,h,hh⟩
    obtain ⟨p,hp,ht⟩ : ∃ p, m ≤ p ∧ atBit M f i k < p := by
      rcases split_lt (atBit M f i k) m with z|z
      · exact ⟨_,refl _,z⟩
      · exact ⟨_,ll z (le_of_lt (next _)),next _⟩
    refine ⟨_,ll h hp,fun j hj => ?_⟩
    rcases ltS.mp hj with rfl|hj'
    · exact ht
    · exact tll (hh j hj') hp
  obtain ⟨m,h,hm⟩ := single
  refine ⟨m,fun j hj k hk => ?_⟩
  rcases (adjoin_iff _ _ _).mp hj with e|rfl
  · exact tll (ih _ e _ hk) h
  · exact hm _ hk


theorem view_mem (hx : M.mem x (Cantor M)) (i : N M) :
    bit (view M x) i = 1 ↔ M.mem i.v x := by
  obtain ⟨r,rfl⟩ := (real_iff _ _).mp hx
  rw [view_eq]
  exact IU821FO.bit_one

theorem chart_exists (h : Indices M d u f) (hm : Mark M d u) : ∃ c, Chart M d u c := by
  obtain ⟨c,hc,he⟩ := map_exists (Boards M d) (f:=chartWord M d u f) (by
    unfold chartWord Free Sets.atPair atBit
    obj311)
  have eq (x) (hx : Fits M d u x) := he x ((mem_boards _ _).mpr hx.1)
  have valid (x) (hx : Fits M d u x) : M.mem (read M c x) (Cantor M) := by
    rw [eq _ hx]
    exact chart_valid _ _ _ _
  have corr (x) (hx : Fits M d u x) (i) (hi : Free M d u i) (k : N M) :
      bit (view M (read M c x)) (atBit M f i k) = 1 ↔ M.mem k.v (read M x i) := by
    rw [view_mem (valid _ hx),eq _ hx,chart_bit h hi]
  refine ⟨c,hc,valid,?_,?_,?_,?_⟩
  · intro x y hx hy e
    rw [eq _ hx,eq _ hy] at e
    exact chart_injective h hx hy e
  · intro r
    obtain ⟨x,hx⟩ := hm.2
    obtain ⟨y,hy,e⟩ := chart_onto h hx r
    exact ⟨y,hy,(eq _ hy).trans e⟩
  · intro x hx w hw
    obtain ⟨a,ha,ad,l,hl⟩ := chart_first h (lo w)
    refine ⟨a,ha,ad,l,fun y hy cy => hw.transfer ?_⟩
    intro j hj
    obtain ⟨i,hi,hf,k,hk,rfl⟩ := hl _ hj
    have e := (corr x hx i hf k).trans ((cy i hi k hk).trans (corr y hy i hf k).symm)
    rw [IU821FO.bit_one,IU821FO.bit_one] at e
    unfold bit
    simp only [e]
  · intro x hx a ha ad l
    obtain ⟨n,hn⟩ := chart_bound f ha l
    refine ⟨IU821FO.Cyl (view M (read M c x)) n,fun r hr => ?_⟩
    obtain ⟨y,hy,ey⟩ := chart_onto h hx r
    have e := (eq _ hy).trans ey
    refine ⟨_,hy,?_,e⟩
    intro i hi k hk
    by_cases hu : ∃ z, M.atPair u i z
    · obtain ⟨z,hz⟩ := hu
      rw [read_on hx.1.1 (hx.2 _ hz),read_on hy.1.1 (hy.2 _ hz)]
    · have fi : Free M d u i := ⟨ad i hi,hu⟩
      rw [← corr x hx i fi,← corr y hy i fi,e,view_eq,(IU821FO.agreeCyl hr) _ (hn _ hi _ hk)]

theorem actual_selection (ad : AD M) (hm : Mark M d u) (fi : Injects M d f)
    (toN : ∀ i, M.mem i d → M.mem (read M f i) M.omega)
    (bp : MarkedBP M d u) : LocalSelection M d u := by
  by_cases ex : ∃ r, Free M d u r
  · obtain ⟨r,hr⟩ := ex
    obtain ⟨_,hi⟩ := indices hr fi toN
    obtain ⟨_,hc⟩ := chart_exists hi hm
    exact chart_selection ad hc bp
  obtain ⟨x,hx⟩ := hm.2
  intro R _ total
  obtain ⟨p,hp⟩ := total x hx
  obtain ⟨g,hg,he⟩ := map_exists (Boards M d) (V.const p)
  refine ⟨g,hg,plain ?_,fun _ _ _ => bp _ (by obj311)⟩
  intro y hy
  have e : x = y := by
    apply On.ext hx.1.1 hy.1.1
    intro i hi
    have pin : ∃ z, M.atPair u i z :=
      Classical.byContradiction fun hn => ex ⟨i,hi,hn⟩
    obtain ⟨z,hz⟩ := pin
    rw [read_on hx.1.1 (hx.2 _ hz),read_on hy.1.1 (hy.2 _ hz)]
  rwa [he _ ((mem_boards _ _).mpr hy.1),← e]

end IU311Internal
