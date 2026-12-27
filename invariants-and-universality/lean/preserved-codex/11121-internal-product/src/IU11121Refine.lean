import IU11121Tables
/-! Exact refinement of a finite table by all assignments on the
new coordinates. The bijection itself belongs to the model. -/
set_option maxHeartbeats 6500000
set_option maxRecDepth 2500
open IU16410 IU16410.ZFCModel
namespace IU11121.ProductSpace
variable {V : ZFCModel.{0}} {j k x y b c u v w a d e f g p q r t s i n : V.obj}
open IU11121.Extension (Controls)
theorem mono_controls {A : V.obj} (c : Controls V x e u) (sub : V.sub u A) : Controls V x e A :=
  fun _ _ rx tx h => c _ _ rx tx fun i y m => h i y (sub i m)

theorem merge (uv : V.sub u v) (diff : Diff V.toSets v u w)
    (ma : V.Map a u V.two) (md : V.Map d w V.two) :
    ∃ f, V.Map f v V.two ∧ V.sub a f ∧ V.sub d f := by
  obtain ⟨R,hR⟩ := V.relate v V.two (push a (V.env d))
    (fun s => V.atPair (s 2) (s 0) (s 1) ∨ V.atPair (s 3) (s 0) (s 1)) (by sets16410)
  obtain ⟨f,m,sel⟩ := select hR (by
    intro i hi
    by_cases h : V.mem i u
    · exact ⟨_,(ma.2 _ h).1,.inl (ma.2 _ h).2⟩
    · have t := md.2 _ ((diff i).mpr ⟨hi,h⟩)
      exact ⟨_,t.1,.inr t.2⟩)
  have wv : V.sub w v := fun i h => ((diff i).mp h).1
  refine ⟨f,m,(graph_sub (V := V) ma m uv).mpr ?_,(graph_sub (V := V) md m wv).mpr ?_⟩
  · intro i hi
    exact (map_at ma ((sel _ (uv _ hi)).resolve_right
      (fun t => ((diff _).mp (pair_domain md t).1).2 hi))).symm
  · intro i hi
    exact (map_at md ((sel _ (wv _ hi)).resolve_left
      (fun t => ((diff _).mp hi).2 (pair_domain ma t).1))).symm

theorem restricted (m : V.Map f v V.two) (uv : V.sub u v) :
    ∃ a, V.Map a u V.two ∧ V.sub a f := by
  obtain ⟨a,ma,h⟩ := restrict_map (V := V) m uv
  exact ⟨a,ma,(graph_sub (V := V) ma m uv).mpr (fun i hi => (h _ hi).symm)⟩

theorem sub_unique (a1 : V.Map a u V.two) (a2 : V.Map b u V.two)
    (m : V.Map f v V.two) (h : V.sub a f) (g : V.sub b f) : a = b :=
  V.map_ext a1 a2 fun _ hi => (map_at m (h _ (a1.2 _ hi).2)).symm.trans
    (map_at m (g _ (a2.2 _ hi).2))

theorem refine_equiv (sp : Space V j x) (ax : V.sub e x)
    (uv : V.sub u v) (vj : V.sub v j) (diff : Diff V.toSets v u w)
    (c : Controls V x e u) (ta : Table V u e a) (tb : Table V v e b)
    (extra : Space V w d) (pr : V.Product a d p) : V.Equinum b p := by
  let Q := fun f z => ∃ l r, z = V.ordered l r ∧ V.sub l f ∧ V.sub r f
  obtain ⟨R,hR⟩ := V.relate b p (V.env j) (fun s => Q (s 0) (s 1))
    (by unfold Q; sets16410)
  change V.Rel b p R Q at hR
  have wv : V.sub w v := fun i h => ((diff i).mp h).1
  have uj := join_sub (V := V) uv vj
  obtain ⟨F,m,sel⟩ := select hR (by
    intro f hf
    obtain ⟨mf,z,ze,sz⟩ := (tb _).mp hf
    obtain ⟨l,ml,lf⟩ := restricted (V := V) mf uv
    obtain ⟨r,mr,rf⟩ := restricted (V := V) mf wv
    have la := (ta l).mpr ⟨ml,z,ze,join_sub (V := V) lf sz⟩
    exact ⟨_,(pr _).mpr ⟨_,_,la,(extra _).mpr mr,rfl⟩,l,r,rfl,lf,rf⟩)
  have data (f) (h : V.mem f b) :
      ∃ l r, V.Map l u V.two ∧ V.Map r w V.two ∧ V.app F f = V.ordered l r ∧ V.sub l f ∧ V.sub r f := by
    obtain ⟨l,r,la,rd,e⟩ := (pr _).mp (m.2 _ h).1
    obtain ⟨l',r',e',hl,hr⟩ := sel f h
    obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) (e.symm.trans e')
    exact ⟨l,r,((ta _).mp la).1,(extra _).mp rd,e,hl,hr⟩
  refine ⟨F,m,?_,?_⟩
  · intro f g hf hg eq
    obtain ⟨l,r,ml,mr,e,lf,rf⟩ := data f hf
    obtain ⟨l',r',_,_,e',lg,rg⟩ := data g hg
    obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) (e.symm.trans (eq.trans e'))
    have mf := ((tb _).mp hf).1
    have mg := ((tb _).mp hg).1
    apply V.map_ext mf mg
    intro i hi
    by_cases h : V.mem i u
    · exact (map_at mf (lf _ (ml.2 _ h).2)).trans (map_at mg (lg _ (ml.2 _ h).2)).symm
    have iw := (diff _).mpr ⟨hi,h⟩
    exact (map_at mf (rf _ (mr.2 _ iw).2)).trans (map_at mg (rg _ (mr.2 _ iw).2)).symm
  · intro z hz
    obtain ⟨l,r,la,rd,rfl⟩ := (pr _).mp hz
    have ml := ((ta _).mp la).1
    have mr := (extra _).mp rd
    obtain ⟨f,mf,lf,rf⟩ := merge (V := V) uv diff ml mr
    obtain ⟨y,my,pad'⟩ := pad (V := V) vj mf
    have fy := (graph_sub (V := V) mf my vj).mpr fun i hi => (pad' _ (vj _ hi)).1 hi
    have ye := (evaluates sp ax uj c ta ((sp _).mpr my) ml (join_sub (V := V) lf fy)).mp la
    have fb := (tb _).mpr ⟨mf,y,ye,fy⟩
    obtain ⟨l',r',ml',mr',e,lf',rf'⟩ := data f fb
    exact ⟨f,fb,e.trans (congrArg₂ V.ordered (sub_unique (V := V) ml' ml mf lf' lf)
      (sub_unique (V := V) mr' mr mf rf' rf))⟩

theorem full_table (sp : Space V j x) (uj : V.sub u j) (su : Space V u a) : Table V u x a := by
  intro t
  rw [su]
  refine ⟨fun m => ⟨m,?_⟩,And.left⟩
  obtain ⟨r,mr,h⟩ := pad (V := V) uj m
  exact ⟨r,(sp _).mpr mr,(graph_sub (V := V) m mr uj).mpr fun i hi => (h _ (uj _ hi)).1 hi⟩

end IU11121.ProductSpace
