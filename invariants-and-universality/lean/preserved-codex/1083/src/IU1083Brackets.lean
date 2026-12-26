import IU1083Join

/-! Select child brackets simultaneously from a single ground relation.
Both output graphs, the union open, and each finite intersection open
are formed using ground operations. -/
noncomputable section
namespace IU1083.FO.Boundary
open IU1082 IUActualGroundForcing ZFSet Represented Numbers Text IU1083.Bracket Counts Streams
open scoped ENNReal
variable {M : Z} {n : ℕ}

theorem project (c : Bool) : ∀ᶠ M in finiteZFC, ∀ l u : ℕ → Z,
    graph (fun i => pair (l i) (u i)) ∈ M → graph (if c then l else u) ∈ M := by
  have d : Represented (fun M (e : Env 3) =>
      ∃ v ∈ M, pair (e 1) v ∈ e 2 ∧ ∃ x ∈ M, ∃ y ∈ M, v = pair x y ∧
        (if c then x else y) = e 0) := by
    apply Represented.some
    apply both
    · apply pairMem
    apply Represented.some
    apply Represented.some
    apply both
    · apply pairEq
    · cases c <;> simp only [Bool.false_eq_true,↓reduceIte] <;> apply equal
  filter_upwards [basic,make d] with M b k l u h
  apply k _ (nilIn.push h)
  intro i
  have p := graph_value b h i
  obtain ⟨hl,hu⟩ := components b.trans (Numbers.singleton b p) (mem_singleton.mpr rfl)
  constructor
  · cases c
    · exact hu
    · exact hl
  intro z _
  change (∃ v ∈ M, pair (nat i) v ∈ graph (fun i => pair (l i) (u i)) ∧
    ∃ x ∈ M, ∃ y ∈ M, v = pair x y ∧ (if c then x else y) = z) ↔ _
  rw [ite_apply]
  constructor
  · rintro ⟨v,_,hv,x,_,y,_,rfl,t⟩
    obtain ⟨rfl,rfl⟩ := pair_inj.mp ((mem_graph _ _ _).mp hv)
    exact t
  · exact fun t => ⟨_,p,(mem_graph _ _ _).mpr rfl,_,hl,_,hu,rfl,t⟩

def Near (M : Z) (a : Code) (k : ℕ) :=
  ∃ L ∈ M, ∃ U ∈ M, Good M a.raw L U ∧ price U + price L < 1 + err k

def Request (M A k i t : Z) := ∃ x ∈ M, pair i x ∈ A ∧ ∃ l ∈ M, ∃ u ∈ M, t = pair l u ∧
  Good M x l u ∧ ∃ j ∈ M, Plus k i j ∧ ∃ v ∈ M, v = nat 1 ∧ Tight M u l v j

theorem request_def : Represented (fun M (e : Env 4) => Request M (e 2) (e 3) (e 1) (e 0)) := by
  unfold Request
  apply Represented.some
  apply both
  · apply pairMem
  apply Represented.some
  apply Represented.some
  apply both
  · apply pairEq
  apply both
  · apply good_def
  apply Represented.some
  apply both
  · apply plus_def
  apply Represented.some
  apply both
  · exact code_def true 0
  · apply tight_def

theorem child_brackets : ∀ᶠ M in finiteZFC, ∀ (a : ℕ → Code) (k : ℕ),
    graph (fun i => (a i).raw) ∈ M → (∀ i, Near M (a i) (k+i)) →
    ∃ l u, graph l ∈ M ∧ graph u ∈ M ∧ ∀ i, Good M (a i).raw (l i) (u i) ∧
      price (u i) + price (l i) < 1 + err (k+i) := by
  filter_upwards [basic,choose request_def,project true,project false] with M b t p q a k ha h
  obtain ⟨s,hs,r⟩ := t _ ((nilIn.push (natural b k)).push ha) (by
    intro i
    obtain ⟨L,hl,U,hu,g,v⟩ := h i
    refine ⟨_,b.pair hl hu,_,graph_value b ha i,(mem_graph _ _ _).mpr rfl,
      L,hl,U,hu,rfl,g,_,natural b (k+i),(binary_iff _ _ _ _).mpr rfl,_,natural b 1,rfl,
      (tight_iff b 1 _).mpr ?_⟩
    simpa using v)
  have one (i : ℕ) : ∃ L U, s i = pair L U ∧ Good M (a i).raw L U ∧
      price U + price L < 1 + err (k+i) := by
    have u : Request M (graph fun i => (a i).raw) (nat k) (nat i) (s i) := r i
    obtain ⟨x,_,e,l,_,v,_,f,g,j,_,u,_,_,rfl,w⟩ := u
    obtain rfl := (mem_graph _ _ _).mp e
    obtain rfl := (binary_iff _ _ _ _).mp u
    exact ⟨_,_,f,g,by simpa using (tight_iff b 1 _).mp w⟩
  choose l u e using one
  have eq : s = fun i => pair (l i) (u i) := funext fun i => (e i).1
  rw [eq] at hs
  exact ⟨l,u,p l u hs,q l u hs,fun i => (e i).2⟩

def upper (u : ℕ → Z) := sUnion (ZFSet.range u)
def lower (l : ℕ → Z) (n : ℕ) := words.sep fun w =>
  ∀ i < n, ∃ t : Word, tag t ∈ l i ∧ ∃ s : Word, tag s = w ∧ t <+: s

theorem upper_mem : ∀ᶠ M in finiteZFC, ∀ u, graph u ∈ M → upper u ∈ M := by
  filter_upwards [basic,Streams.image] with M b k u h
  exact b.union _ (k u h)

theorem lower_mem : ∀ᶠ M in finiteZFC, ∀ l, graph l ∈ M → ∀ n, lower l n ∈ M := by
  have d : Represented (fun M (e : Env 3) => ∀ i ∈ e 1, ∃ v ∈ M, pair i v ∈ e 2 ∧ Listed M v (e 0)) := by
    apply allIn
    apply Represented.some
    apply both
    · apply pairMem
    · apply listed_def
  filter_upwards [basic,words_mem,d.sep] with M b hw k l hl n
  convert k _ ((nilIn.push hl).push (natural b n)) _ hw using 1
  apply ZFSet.ext
  intro w
  rw [lower,mem_sep,mem_sep]
  refine and_congr_right fun h => ?_
  obtain ⟨s,rfl⟩ := mem_range.mp h
  constructor
  · intro f i hi
    obtain ⟨j,hj,rfl⟩ := in_nat (i := n) hi
    obtain ⟨t,ht,v,e,r⟩ := f j hj
    obtain rfl := tag_inj e
    exact ⟨_,graph_value b hl j,(mem_graph _ _ _).mpr rfl,(listed_iff b _).mpr ⟨t,ht,r⟩⟩
  · intro f i hi
    obtain ⟨v,_,e,p⟩ := f _ (nat_lt.mpr hi)
    rw [← (mem_graph l i _).mp e] at p
    obtain ⟨t,ht,r⟩ := (listed_iff b s).mp p
    exact ⟨t,ht,s,rfl,r⟩

theorem own {w : Word} {U : Z} (h : tag w ∈ U) : covers U w :=
  ⟨0,fun _ t _ => ⟨_,h,t⟩⟩

theorem outer (u : ℕ → Z) (i : ℕ) : inside (u i) (upper u) :=
  fun _ h => own (mem_sUnion.mpr ⟨_,mem_range_self i,h⟩)

theorem inner (l : ℕ → Z) (n : ℕ) : finiteCover l n (lower l n) := by
  intro w h
  apply own
  refine mem_sep.mpr ⟨tag_mem _,fun i hi => ?_⟩
  obtain ⟨t,ht,r⟩ := h i hi
  exact ⟨t,ht,w,rfl,r⟩

end IU1083.FO.Boundary
