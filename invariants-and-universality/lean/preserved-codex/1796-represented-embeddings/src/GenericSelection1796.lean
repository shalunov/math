import SelectFamilies1796

/-! A Boolean condition may vary with a parameter of the generic quotient.
On agreeing keys it must give the same Boolean value. -/
noncomputable section
namespace IU1796.Groups
open Cardinal Filter EastonBV EastonBV.Name IU1631 IU1632 IU1794.Extension
open FixedCardinal FixedCardinal.SectionHost
universe u

theorem select_bound (h : GCH.{u}) {X : Type u} (key : WTests.{u} → X) (hx : #X ≤ 2 ^ K) :
    ∀ᶠ M in club, ∀ G : Generic M C.{u}, ∀ b : WTests.{u} → C.{u}, Own M b →
    (∀ A D, key A = key D → b A = b D) →
    ∀ P, Selected G P b → Low G P → Minimum G P := by
  obtain ⟨H,hg,hc⟩ := catalogue h key hx
  have cov (A : WTests.{u}) : ∀ᶠ M in club, CountableBased A →
      ∀ G : Generic M C.{u}, ∃ i, Has M i ∧ key (H i) = key A ∧ Into G (H i) A := by
    by_cases ha : CountableBased A
    · obtain ⟨i,k,e⟩ := hc A ha
      filter_upwards [has i,covered _ _ e] with M hi r _ G
      exact ⟨i,hi,k,r G⟩
    · exact Eventually.of_forall fun _ hA => (ha hA).elim
  let vals (b : WTests.{u} → C.{u}) (D : WTests.{u}) (i : Places.{u}) :=
    branch (b (H i)) (pack (H i)) (pack D)
  have data (b : WTests.{u} → C.{u}) (D : WTests.{u}) :=
    (own (IU1631.graph (vals b D))).and
      ((truth_reads Places.{u} _).yes (Raw.family_graph (vals b D)).1)
  have neg (b : WTests.{u} → C.{u}) (i : Places.{u}) := (Truth.atom (b (H i))).neg
  unfold Truth at neg
  have ne : Nonempty Places.{u} := Cardinal.mk_ne_zero_iff.mp
    ((mk_ord_toType _).trans_ne (lt_of_le_of_lt (bot_le : (0 : Cardinal.{u}) ≤ ℵ₀)
      (fixedK_uncountable.trans (cantor _))).ne')
  let i₀ := ne.some
  filter_upwards [diagonal cov,diagonalS fun i => own (H i),diagonal fun b => diagonal (data b),
    diagonal fun b => diagonalS (neg b),interpreted,has i₀,own (pack (H i₀))]
    with M c r l n t hi₀ hz G b hb eq P sel lo
  obtain ⟨D,hd,pd,_⟩ := lo i₀ hi₀ _ hz
  let L := IU1631.graph (vals b D)
  obtain ⟨hl,rd⟩ := l _ hb _ hd
  have read (i : Places.{u}) : Same G (Raw.read L i) (vals b D i) :=
    G.mono (graph_read (vals b D) i).ge G.top
  have pick (i : Places.{u}) (g : G.holds (b (H i))) : Same G (Raw.read L i) (pack (H i)) :=
    (read i).trans (G.mono (sides _ _ _).1 g)
  have rep (A : WTests.{u}) (ha : Own M A) (pa : P A) :=
    t G A ha (((sel A ha).mp pa).1.1)
  refine finish_minimum ⟨L,hl,rd G,?_,?_⟩ lo
  · intro i hi
    by_cases e : G.holds (b (H i))
    · have p := (sel _ (r i hi)).mpr ⟨hg i,e⟩
      exact ⟨_,r i hi,p,rep _ (r i hi) p,pick i e⟩
    · exact ⟨_,hd,pd,rep _ hd pd,(read i).trans
        (G.mono (sides _ _ _).2 ((n _ hb _ hi G).mpr e))⟩
  · intro A ha pa
    obtain ⟨ca,ga⟩ := (sel A ha).mp pa
    obtain ⟨i,hi,k,m⟩ := c _ ha ca G
    rw [← eq _ _ k] at ga
    have p := (sel _ (r i hi)).mpr ⟨hg i,ga⟩
    obtain ⟨a,s,_⟩ := rep A ha pa
    obtain ⟨d,u,_⟩ := rep _ (r i hi) p
    exact ⟨rep A ha pa,i,hi,_,r i hi,p,pick i ga,a,s,d,u,read_into s u m⟩

theorem profile_bound (α : Type) [Countable α] :
    #(ULift.{u} (Set α)) ≤ 2 ^ K.{u} := by
  rw [mk_uLift,mk_set,lift_power,lift_two]
  exact power_le_power_left (by norm_num)
    ((lift_le.mpr mk_le_aleph0).trans (lift_aleph0.le.trans fixedK_uncountable.le))

end IU1796.Groups
