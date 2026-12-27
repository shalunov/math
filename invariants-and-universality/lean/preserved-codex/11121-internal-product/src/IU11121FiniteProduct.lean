import IU11121Counting
/-! Internally finite products and pattern spaces. -/
set_option maxHeartbeats 6500000
set_option maxRecDepth 2500
open IU16410 IU16410.ZFCModel
namespace IU11121.ProductSpace
variable {V : ZFCModel.{0}} {j k x y b c u v w a d e f g p q r t s i n : V.obj}

theorem fin_sub (ha : FiniteSet V a) (s : V.sub b a) : FiniteSet V b :=
  finite_of_bound (V := V) (sub_bound s) ha

theorem fin_cover (ha : FiniteSet V a) (hb : FiniteSet V b)
    (c : V.obj) (h : ∀ z, V.mem z c → V.mem z a ∨ V.mem z b) : FiniteSet V c := by
  let j := V.sUnion (V.pair a b)
  have aj : V.sub a j := fun z hz => (V.laws.union_spec _ _).mpr
    ⟨_,(V.laws.pair_spec _ _ _).mpr (.inl rfl),hz⟩
  have bj : V.sub b j := fun z hz => (V.laws.union_spec _ _).mpr
    ⟨_,(V.laws.pair_spec _ _ _).mpr (.inr rfl),hz⟩
  obtain ⟨w,hw,aw,bw⟩ := finite_join (V := V) (u := a) (v := b) (j := j) ⟨aj,ha⟩ ⟨bj,hb⟩
  exact fin_sub (V := V) hw.2 (fun z hz => (h z hz).elim
    (aw z) (bw z))

theorem finite_prod (ha : FiniteSet V a) (hb : FiniteSet V b) (pr : V.Product a b p) :
    FiniteSet V p := by
  obtain ⟨B,h⟩ := V.cut (V.power a) (push b (V.env V.omega))
    (fun s => ∀ t, V.Product (s 0) (s 1) t → ∃ n, V.mem n (s 2) ∧ V.Equinum t n)
    (by unfold Sets.Product; sets16410)
  have read (u) : V.mem u B ↔ V.sub u a ∧ ∀ t, V.Product u b t → FiniteSet V t :=
    (h _).trans (and_congr (V.laws.power_spec _ _) Iff.rfl)
  suffices m : V.mem a B from ((read _).mp m).2 _ pr
  refine finite_induction (V := V) (j := a) B ?_ ?_ ⟨fun _ t => t,ha⟩
  · refine (read _).mpr ⟨(finite_zero V a).1,fun t ht => ?_⟩
    have e : t = V.empty := empty_bound (V := V) (by
      intro z hz
      obtain ⟨i,_,bad,_⟩ := (ht _).mp hz
      exact (V.laws.empty_spec i bad).elim)
    subst t
    exact finite_num V V.laws.infinity.1.1
  · intro u i _ ia _ ub
    obtain ⟨sub,fin⟩ := (read _).mp ub
    refine (read _).mpr ⟨fun z hz => ((V.adjoin_iff _ _ _).mp hz).elim
      (sub z) (fun e => e.symm ▸ ia),?_⟩
    intro t ht
    obtain ⟨P,hP⟩ := V.cartesian u b
    obtain ⟨Q,hQ⟩ := V.cartesian (V.singleton i) b
    obtain ⟨R,hR⟩ := V.relate Q b (V.env i) (fun s => s 0 = V.ordered (s 2) (s 1)) (by int16410)
    have qb : V.AtMost Q b := by
      apply disjoint_codes hR
      · intro z hz
        obtain ⟨y,w,yi,wb,rfl⟩ := (hQ _).mp hz
        obtain rfl := (Forcing.singleton_iff V.laws i y).mp yi
        exact ⟨w,wb,rfl⟩
      · exact fun _ _ _ _ _ _ e f => e.trans f.symm
    apply fin_cover (fin _ hP) (finite_of_bound (V := V) qb hb) t
    intro z hz
    obtain ⟨y,w,hy,wb,rfl⟩ := (ht _).mp hz
    rcases (V.adjoin_iff _ _ _).mp hy with yu|rfl
    · exact .inl ((hP _).mpr ⟨_,_,yu,wb,rfl⟩)
    · exact .inr ((hQ _).mpr ⟨_,_,(Forcing.singleton_iff V.laws _ _).mpr rfl,wb,rfl⟩)

theorem finite_space (fin : FiniteSet V j) (sp : Space V j x) : FiniteSet V x := by
  obtain ⟨B,h⟩ := V.cut (V.power j) (push V.two (V.env V.omega))
    (fun s => ∀ t, (∀ r, V.mem r t ↔ V.Map r (s 0) (s 1)) →
      ∃ n, V.mem n (s 2) ∧ V.Equinum t n) (by sets16410)
  have read (u) : V.mem u B ↔ V.sub u j ∧ ∀ t, Space V u t → FiniteSet V t :=
    (h _).trans (and_congr (V.laws.power_spec _ _) Iff.rfl)
  suffices m : V.mem j B from ((read _).mp m).2 _ sp
  refine finite_induction (V := V) (j := j) B ?_ ?_ ⟨fun _ t => t,fin⟩
  · refine (read _).mpr ⟨(finite_zero V j).1,fun t ht => ?_⟩
    have em : V.Map V.empty V.empty V.two := ⟨fun z h => (V.laws.empty_spec _ h).elim,
      fun z h => (V.laws.empty_spec _ h).elim⟩
    have one : t = V.one := by
      apply V.laws.ext
      intro z
      rw [ht,Forcing.one_iff V.laws]
      exact ⟨fun h => V.map_ext h em (fun i h => (V.laws.empty_spec i h).elim),fun e => e.symm ▸ em⟩
    subst t
    exact finite_num V (V.laws.infinity.1.2 _ V.laws.infinity.1.1)
  · intro u i _ ij _ ub
    obtain ⟨sub,sm⟩ := (read _).mp ub
    refine (read _).mpr ⟨fun z hz => ((V.adjoin_iff _ _ _).mp hz).elim
      (sub z) (fun e => e.symm ▸ ij),?_⟩
    intro t ht
    obtain ⟨Y,hY⟩ := V.map_space u V.two
    obtain ⟨P,hP⟩ := V.cartesian Y V.two
    have tp : FiniteSet V V.two := finite_num V
      (V.laws.infinity.1.2 _ (V.laws.infinity.1.2 _ V.laws.infinity.1.1))
    refine finite_of_bound (V := V) ?_ (finite_prod (sm Y hY) tp hP)
    obtain ⟨R,hR⟩ := V.relate t P (push u (V.env i)) (fun s =>
      ∃ g a, s 1 = V.ordered g a ∧ V.atPair (s 0) (s 3) a ∧
        ∀ k, V.mem k (s 2) → ∃ w, V.atPair (s 0) k w ∧ V.atPair g k w) (by sets16410)
    apply disjoint_codes hR
    · intro r hr
      have m := (ht _).mp hr
      have sub' : V.sub u (V.adjoin u i) := fun z hz => (V.adjoin_iff _ _ _).mpr (.inl hz)
      obtain ⟨g,mg,hg⟩ := restrict_map (V := V) m sub'
      have mi := m.2 _ ((V.adjoin_iff _ _ _).mpr (.inr rfl))
      exact ⟨_,(hP _).mpr ⟨_,_,(hY _).mpr mg,mi.1,rfl⟩,g,_,rfl,mi.2,
        fun k hk => ⟨_,(m.2 k (sub' _ hk)).2,hg k hk ▸ (mg.2 k hk).2⟩⟩
    · rintro r w z hr hw hz ⟨g,a,e,ra,rr⟩ ⟨g',a',e',wa,ww⟩
      obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) (e.symm.trans e')
      obtain ⟨l,_,ly,_,q⟩ := (hP _).mp hz
      have eq : g = l := (ordered_inj (M := V) (e.symm.trans q)).1
      have mg := (hY g).mp (eq.symm ▸ ly)
      have mr := (ht _).mp hr
      have mw := (ht _).mp hw
      apply V.map_ext mr mw
      intro k hk
      rcases (V.adjoin_iff _ _ _).mp hk with ku|rfl
      · obtain ⟨v,rv,gv⟩ := rr k ku
        obtain ⟨d,wd,gd⟩ := ww k ku
        exact (map_at mr rv).trans ((map_at mg gv).symm.trans
          ((map_at mg gd).trans (map_at mw wd).symm))
      · exact (map_at mr ra).trans (map_at mw wa).symm

end IU11121.ProductSpace
